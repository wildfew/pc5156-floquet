#!/usr/bin/env python3
"""Check the PC-5156 resonance and branch witnesses in units of pi."""

import argparse
from collections import Counter, deque
from fractions import Fraction


def require(condition, description):
    if not condition:
        raise AssertionError(description)


def weights_in_pi(n, action_in_pi):
    perturbation = min(Fraction(1), action_in_pi - 1) / (1 << n)
    raw = [1 + perturbation * (1 << i) for i in range(n)]
    total = sum(raw)
    return [weight / total for weight in raw]


def energy_table(weights):
    energies = [Fraction(1)]
    for weight in weights:
        energies += [energy - 2 * weight for energy in energies]
    return energies


def check_spectrum(energies, weights):
    residues = Counter(energy % 2 for energy in energies)
    require(len(set(energies)) == len(energies), "distinct unwrapped energies")
    require(residues[1] == 2, "the two polarized residues coincide at pi")
    require(len(residues) == len(energies) - 1, "no other unsplit collision")

    # This angle only checks the spectral and branch formulas. Its control
    # time is unspecified. The proof chooses an angle inside a reachable ball.
    split = min(weights) / 100
    split_residues = {(1 + split) % 2, (1 - split) % 2}
    require(len(split_residues) == 2, "the two cat residues differ")
    require(split_residues.isdisjoint(residues), "cats avoid all old residues")
    return split


def check_equal_cat_branch(energies, weights):
    # For a lift with endpoint corrections 0 and 1, some bit flip on the
    # increasing path has a nonzero integer correction. Among all nonzero
    # integers q, |q-weight| is minimized at q = 1 for 0 < weight < 1.
    path = [(1 << i) - 1 for i in range(len(weights) + 1)]
    nonzero_lift_costs = []
    for index, (left, right) in enumerate(zip(path, path[1:])):
        weight = weights[index]
        require(0 < weight < 1, "nearest nonzero lift is 1")
        require(energies[right] - energies[left] == -2 * weight, "path slope")
        nonzero_lift_costs.append(2 * (1 - weight))
    lower = min(nonzero_lift_costs)

    # A lift that jumps exactly when the maximum-weight bit flips saturates
    # the lower bound. Check the attaining lift on every hypercube edge.
    maximum_bit = 1 << weights.index(max(weights))
    lifted = [energy + 2 * bool(state & maximum_bit)
              for state, energy in enumerate(energies)]
    require(lifted[0] == lifted[-1] == 1, "equal cat midpoint")
    observed = max(
        abs(lifted[state] - lifted[state | (1 << i)])
        for state in range(len(energies))
        for i in range(len(weights))
        if not state & (1 << i)
    )
    require(observed == lower, "the exact equal-branch edge minimax")
    return lower / 2


def check_unequal_cat_branch(split):
    require(0 < split < Fraction(1, 2), "nearest nonzero integer is -1")

    # The basis transformation from the +/- cats to the polarized states
    # gives off-diagonal element (lambda_plus - lambda_minus)/2.
    large_offset = 10**100
    for plus, minus in [(0, 1), (1, 0), (large_offset, -large_offset),
                        (large_offset, large_offset + 1)]:
        lambda_plus = 1 + split + 2 * plus
        lambda_minus = 1 - split + 2 * minus
        observed = abs(lambda_plus - lambda_minus) / 2
        require(observed == abs(split + plus - minus), "cat matrix element")
        require(observed >= 1 - split, "nonzero relative lift bound")
    require(abs(split - 1) == 1 - split, "attaining relative lift")
    return 1 - split


def check_distance_to_logarithm(split, off_diagonal_lower):
    # The endpoint block of A-A0 is d I + c X - Z in units of pi, with
    # d=1+n_plus+n_minus. Its norm is |d|+sqrt(1+c**2). If d is nonzero,
    # the squared norm is at least 4. If d vanishes, the lift difference
    # is odd and the unequal-cat bound applies.
    distance_squared = 1 + off_diagonal_lower**2
    require(distance_squared < 4, "all nonzero midpoint lifts cost more")

    plus, minus = -1, 0
    midpoint = 1 + plus + minus
    coefficient = split + plus - minus
    require(midpoint == 0, "minimizing endpoint midpoint")
    require(1 + coefficient**2 == distance_squared, "minimizing endpoint norm")


def lie_closure_size(n):
    # Encode a Pauli string by masks (x, z). The commutator is a nonzero
    # scalar times the XOR string when the symplectic parity is odd.
    generators = []
    for i in range(n):
        bit = 1 << i
        generators += [(bit, 0), (bit, bit), (0, bit)]
    generators += [(0, 3 << i) for i in range(n - 1)]

    # Right-normed iterated brackets with generators span the generated Lie
    # algebra by Jacobi. Nonidentity Pauli strings are linearly independent.
    queue = deque(generators)
    visited = set(generators)
    while queue:
        x, z = queue.popleft()
        for u, v in generators:
            parity = ((x & v).bit_count() + (z & u).bit_count()) % 2
            target = (x ^ u, z ^ v)
            if parity and target not in visited:
                visited.add(target)
                queue.append(target)
    require((0, 0) not in visited, "closure excludes identity")
    return len(visited)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-sites", type=int, default=12)
    parser.add_argument("--max-lie-sites", type=int, default=7)
    args = parser.parse_args()
    if min(args.max_sites, args.max_lie_sites) < 2:
        parser.error("the maximum sizes must be at least two")

    print("Exact spectral and branch checks (angles normalized by pi)")
    print("N  x/pi           states  equal L0 lower   unequal L0 lower")
    for n in range(2, args.max_sites + 1):
        for action in [Fraction(1000001, 1000000), Fraction(6, 5)]:
            weights = weights_in_pi(n, action)
            require(sum(weights) == 1, "polarized energies are +pi and -pi")
            require(n * max(weights) < action, "strict control time slack")
            energies = energy_table(weights)
            split = check_spectrum(energies, weights)
            equal = check_equal_cat_branch(energies, weights)
            unequal = check_unequal_cat_branch(split)
            check_distance_to_logarithm(split, unequal)
            require(min(equal, unequal) == 1 - max(weights), "common lower bound")
            print(f"{n:2d} {str(action):14s} {len(energies):6d}  {float(equal):.12f}      "
                  f"{float(unequal):.12f}")

    print("\nPauli Lie closure on the nearest-neighbor chain")
    print("N  distinct nonidentity strings  expected 4**N-1")
    for n in range(2, args.max_lie_sites + 1):
        count = lie_closure_size(n)
        expected = 4**n - 1
        require(count == expected, "chain controls generate su(2**N)")
        print(f"{n:2d} {count:28d} {expected:18d}")

    print("\nAll checks passed, including the squared distance to the nearest exact logarithm.")
    print("Displayed decimals are rounded from exact rationals.")
    print("Control time for the illustrative splitting angle is unspecified.")


if __name__ == "__main__":
    main()
