#!/usr/bin/env python3
"""Generate and replay nearest-neighbor pulse words with Decimal arithmetic."""

import argparse
from decimal import Decimal, localcontext
from typing import NamedTuple


class Pulse(NamedTuple):
    pauli: str
    angle: Decimal


def sin_cos(angle):
    sine, cosine = angle, Decimal(1)
    sine_term, cosine_term = sine, cosine
    step = 1
    while True:
        sine_term *= -angle * angle / ((2 * step) * (2 * step + 1))
        cosine_term *= -angle * angle / ((2 * step - 1) * (2 * step))
        updated = (sine + sine_term, cosine + cosine_term)
        if updated == (sine, cosine):
            return updated
        sine, cosine = updated
        step += 1


def arcsin(value):
    total = term = value
    step = 0
    while True:
        term *= value * value * (2 * step + 1) ** 2 / ((2 * step + 2) * (2 * step + 3))
        updated = total + term
        if updated == total:
            return updated
        total = updated
        step += 1


def arctan(value):
    total = power = value
    step = 1
    while True:
        power *= -value * value
        updated = total + power / (2 * step + 1)
        if updated == total:
            return updated
        total = updated
        step += 1


def pi_decimal():
    return 16 * arctan(Decimal(1) / 5) - 4 * arctan(Decimal(1) / 239)


def rotation_word(pauli, angle):
    """Return pulses in the order in which they act on a state vector."""
    sites = [index for index, letter in enumerate(pauli) if letter != "I"]
    if len(sites) <= 2:
        return [Pulse(pauli, angle)]

    # Assign the longer interval to the factor that occurs just twice.
    pivot = sites[len(sites) // 2]
    pivot_a, pivot_b = {"X": "YZ", "Y": "ZX", "Z": "XY"}[pauli[pivot]]
    left = pauli[:pivot] + pivot_a + "I" * (len(pauli) - pivot - 1)
    right = "I" * pivot + pivot_b + pauli[pivot + 1:]

    # AB = iC. This specializes the five-pulse identity in Clinton,
    # Bausch and Cubitt, arXiv:2003.06886, Eq. (46). Its rightmost factor
    # acts first. Recursively expand each factor into physical pulses.
    b = arcsin(abs(sin_cos(angle)[0]).sqrt())
    a = b.copy_sign(angle) / 2
    sine_b, cosine_b = sin_cos(b)
    u = -arctan(sin_cos(2 * a)[1] * sine_b / cosine_b) / 2
    word = []
    for part, part_angle in [(right, u), (left, -a), (right, b), (left, a), (right, u)]:
        word.extend(rotation_word(part, part_angle))
    return word


def quarter_turn(real, imag, exponent):
    if exponent == 0:
        return real, imag
    if exponent == 1:
        return -imag, real
    if exponent == 2:
        return -real, -imag
    return imag, -real


def pauli_masks(pauli):
    x_mask = z_mask = 0
    for index, letter in enumerate(pauli):
        if letter in "XY":
            x_mask |= 1 << index
        if letter in "YZ":
            z_mask |= 1 << index
    return x_mask, z_mask


def diagonal_phases(weights):
    energies = [sum(weights)]
    for weight in weights:
        energies += [energy - 2 * weight for energy in energies]

    phases = []
    for energy in energies:
        sine, cosine = sin_cos(energy)
        phases.append((cosine, -sine))
    return phases


def replay_word(word, phases):
    """Multiply the signed Pauli rotations by the diagonal first stage."""
    dimension = len(phases)
    zero = (Decimal(0), Decimal(0))
    matrix = [[zero] * dimension for _ in range(dimension)]
    for column, phase in enumerate(phases):
        matrix[column][column] = phase

    for pulse in word:
        sine, cosine = sin_cos(pulse.angle)
        x_mask, z_mask = pauli_masks(pulse.pauli)
        count_y = pulse.pauli.count("Y")
        updated = []
        for row in range(dimension):
            source = row ^ x_mask
            exponent = (count_y + 2 * (source & z_mask).bit_count() - 1) % 4
            updated_row = []
            for diagonal, off_diagonal in zip(matrix[row], matrix[source]):
                real, imag = quarter_turn(*off_diagonal, exponent)
                updated_row.append((cosine * diagonal[0] + sine * real,
                                    cosine * diagonal[1] + sine * imag))
            updated.append(updated_row)
        matrix = updated
    return matrix


def validate_word(word, weights, split, sine_lower_bound):
    phases = diagonal_phases(weights)
    if min(abs(imag) for _, imag in phases[1:-1]) < sine_lower_bound:
        raise ArithmeticError("an interior string violates the sine bound")
    matrix = replay_word(word, phases)
    dimension = len(phases)
    sine, cosine = sin_cos(split)
    error_squared = Decimal(0)
    for column, (real, imag) in enumerate(phases):
        complement = column ^ (dimension - 1)
        for row in range(dimension):
            expected_real = expected_imag = Decimal(0)
            if row == column:
                expected_real, expected_imag = cosine * real, cosine * imag
            elif row == complement:
                expected_real, expected_imag = sine * imag, -sine * real
            real_error = matrix[row][column][0] - expected_real
            imag_error = matrix[row][column][1] - expected_imag
            error_squared += real_error**2 + imag_error**2

    error = error_squared.sqrt()
    identity_gap = 2 * abs(sin_cos(split / 2)[0])
    polar_real, polar_imag = matrix[-1][0]
    measured_flip = (polar_real**2 + polar_imag**2).sqrt()
    if not (error < identity_gap * Decimal("1e-24") and measured_flip > split / 2):
        raise ArithmeticError("the replay did not resolve the intended nonzero rotation")
    return error, identity_gap, measured_flip


def run_case(n, action_in_pi, show_word):
    pi = pi_decimal()
    action = pi * action_in_pi
    period = action / n
    perturbation = min(Decimal(1), action_in_pi - 1) / (1 << n)
    weights = [1 + perturbation * (1 << index) for index in range(n)]
    total_weight = sum(weights)
    weights = [pi * weight / total_weight for weight in weights]
    slack = period - max(weights)

    depth = (n - 2).bit_length()
    sine_lower_bound = 2 * perturbation / (n + 1)
    max_angle = min(Decimal(1) / 8, (action - pi) / (16 * n * 5**depth))
    split = min(sine_lower_bound / (8 * n), 4 * (max_angle / 4) ** (1 << depth))
    branch_error = split + 2 * pi * n * (split / sine_lower_bound)**2
    if branch_error >= Decimal(1) / (4 * n):
        raise AssertionError("split exceeds the analytical branch error budget")
    word = rotation_word("X" * n, split)
    duration = sum(abs(pulse.angle) for pulse in word)
    if not 0 < duration <= slack / 4 or len(word) > 5**depth:
        raise AssertionError("pulse word exceeds the synthesis budget")
    for pulse in word:
        sites = [index for index, letter in enumerate(pulse.pauli) if letter != "I"]
        if not (1 <= len(sites) <= 2 and sites[-1] - sites[0] <= 1):
            raise AssertionError("pulse support is outside the nearest-neighbor chain")

    error, gap, flip = validate_word(word, weights, split, sine_lower_bound)
    print(f"{n:2d} {str(action_in_pi):10s} {len(word):6d} {slack:.5E}  {duration:.5E}  "
          f"{split:.5E}  {flip:.5E}  {error:.2E}  {error / gap:.2E}")
    if show_word:
        print("    Initial simultaneous Z rotations in site order:")
        for site, angle in enumerate(weights, start=1):
            print(f"    {site:3d} Z {angle}")
        print("    Pauli rotations in chronological order:")
        for index, pulse in enumerate(word, start=1):
            print(f"    {index:3d} {pulse.pauli} {pulse.angle}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sites", type=int, nargs="+", default=[3, 4, 5], choices=range(2, 7))
    parser.add_argument("--precision", type=int, default=110)
    parser.add_argument("--show-word", action="store_true")
    args = parser.parse_args()
    minimum_precision = 110 if 6 in args.sites else 70
    if args.precision < minimum_precision:
        parser.error(f"use at least {minimum_precision} decimal digits for the requested chain sizes")

    print(f"Deterministic Decimal replay at {args.precision} digits, with J=1")
    print(" N x/pi       pulses slack        duration     delta        polar flip   residual  rel. residual")
    with localcontext() as context:
        context.prec = args.precision
        for n in args.sites:
            for action in [Decimal("1.000001"), Decimal("1.2")]:
                run_case(n, action, args.show_word)
    print("All words passed the time, support, branch-parameter and nonzero-rotation checks.")
    print("Residual is Frobenius distance to exp(-i delta X^N)D.")
    print("Relative residual divides by the operator-norm distance from that target to D.")


if __name__ == "__main__":
    main()
