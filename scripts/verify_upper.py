#!/usr/bin/env python3
"""Reproduce finite matrix checks for the positive Floquet logarithm bound."""

import math

import numpy as np
import scipy
from scipy.linalg import expm, logm


def multiply_series(left, right, max_degree):
    """Multiply matrix-valued series indexed by exponent tuples."""
    product = {}
    for left_powers, left_matrix in left.items():
        for right_powers, right_matrix in right.items():
            powers = tuple(a + b for a, b in zip(left_powers, right_powers))
            if sum(powers) <= max_degree:
                product[powers] = product.get(powers, 0) + left_matrix @ right_matrix
    return product


def add_scaled(target, source, scale):
    for powers, matrix in source.items():
        target[powers] = target.get(powers, 0) + scale * matrix


def propagator_series(segments, identity, zero, max_degree):
    propagator = {zero: identity}
    for generator in segments:
        power = {zero: identity}
        segment = power.copy()
        for order in range(1, max_degree + 1):
            power = multiply_series(power, generator, max_degree)
            add_scaled(segment, power, 1 / math.factorial(order))
        propagator = multiply_series(segment, propagator, max_degree)
    return propagator


def logarithm_series(propagator, identity, zero, max_degree):
    increment = {powers: matrix for powers, matrix in propagator.items() if powers != zero}
    power = {zero: identity}
    logarithm = {}
    for order in range(1, max_degree + 1):
        power = multiply_series(power, increment, max_degree)
        add_scaled(logarithm, power, (-1) ** (order - 1) / order)
    return logarithm


def is_connected(labels, supports):
    reached = {labels[0]}
    for _ in labels:
        reached |= {
            j for j in labels if any(supports[j] & supports[i] for i in reached)
        }
    return len(reached) == len(labels)


def three_qubit_checks():
    rng = np.random.default_rng(5156)
    supports = [frozenset(sites) for sites in [(0,), (1, 2), (1,), (0, 1)]]
    durations = [0.23, 0.17]
    identity = np.eye(8, dtype=complex)
    max_degree = 4
    zero = (0,) * len(supports)
    units = [
        tuple(int(i == j) for i in range(len(supports))) for j in range(len(supports))
    ]

    def supported_hermitian(sites):
        dim = 2 ** len(sites)
        matrix = rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim))
        hermitian = (matrix + matrix.conj().T) / 2
        hermitian /= 4 * np.linalg.norm(hermitian, 2)
        order = sorted(sites) + sorted(set(range(3)) - sites)
        full = np.kron(hermitian, np.eye(8 // dim)).reshape([2] * 6)
        permutation = [order.index(site) for site in range(3)]
        return full.transpose(permutation + [i + 3 for i in permutation]).reshape(8, 8)

    generators = [
        [-1j * supported_hermitian(sites) for sites in supports] for _ in durations
    ]
    segments = [
        {unit: dt * a for unit, a in zip(units, g)}
        for dt, g in zip(durations, generators)
    ]
    period = sum(durations)
    strength = max(
        sum(np.linalg.norm(g[j], 2) for j, sites in enumerate(supports) if i in sites)
        for g in generators
        for i in range(3)
    )
    propagator = propagator_series(segments, identity, zero, max_degree)
    logarithm = logarithm_series(propagator, identity, zero, max_degree)
    disconnected_norms = []
    grouped = {}
    coefficients = {}

    for powers, matrix in logarithm.items():
        order = sum(powers)
        labels = [j for j, power in enumerate(powers) if power]
        coefficient = 1j * matrix
        assert np.linalg.norm(coefficient - coefficient.conj().T, 2) <= 1e-14
        coefficients[order] = coefficients.get(order, 0) + matrix
        if not is_connected(labels, supports):
            disconnected_norms.append(np.linalg.norm(matrix, 2))
            continue
        union = frozenset().union(*(supports[j] for j in labels))
        grouped[order, union] = grouped.get((order, union), 0) + matrix

    assert disconnected_norms and max(disconnected_norms) <= 1e-14
    kappa = 0.2
    for order in range(1, max_degree + 1):
        base = 4 * math.exp(2 * kappa) * order * strength * period
        bound = math.exp(2 * kappa) * strength * period * order * base ** (order - 1)
        for site in range(3):
            actual = sum(
                math.exp(kappa * len(union)) * np.linalg.norm(matrix, 2)
                for (degree, union), matrix in grouped.items()
                if degree == order and site in union
            )
            assert actual <= bound

    z = 0.01
    unitary = expm(z * durations[1] * sum(generators[1])) @ expm(
        z * durations[0] * sum(generators[0])
    )
    residual = np.linalg.norm(
        logm(unitary) - sum(z ** m * a for m, a in coefficients.items()), 2
    )
    assert residual <= 1e-13

    print(f"Disconnected monomials checked: {len(disconnected_norms)}")
    print(f"Largest disconnected coefficient norm: {max(disconnected_norms):.5g}")
    print(f"Degree-four series residual at z=0.01: {residual:.5g}")


def endpoint_checks():
    one = np.eye(2)
    identity = np.eye(4, dtype=complex)
    pauli_x = np.array([[0., 1.], [1., 0.]])
    pauli_z = np.diag([1., -1.])
    onsite = np.kron(pauli_z, one) + np.kron(one, pauli_z)
    first_interaction = np.kron(pauli_x, pauli_x)
    second_interaction = np.kron(pauli_z, pauli_x)
    c = 1 / (32 * math.pi)
    disk_budget = math.exp(2 * math.pi) + 2 * math.exp(4 * math.pi)
    max_log_ratio = 0.
    max_error_ratio = 0.
    min_clearance_ratio = math.inf
    cases = 0

    # Spectral sectors of the other N-2 qubits are shifts by their
    # magnetization. This keeps each matrix calculation at dimension four.
    for n in (104, 208):
        order = math.floor(c * n)
        for x in (math.pi, 1e-3):
            period = x / n
            radius = 2 * math.pi / x
            for beta in (0.25, 2 ** -10):
                q = beta * period
                first = -1j * period / 2 * ((1 - beta) * onsite + beta * first_interaction)
                second = -1j * period / 2 * ((1 - beta) * onsite + beta * second_interaction)
                segments = [{(1,): first}, {(1,): second}]
                series = propagator_series(segments, identity, (0,), order)
                coefficients = {
                    powers: 1j * matrix
                    for powers, matrix in logarithm_series(series, identity, (0,), order).items()
                }
                for a in coefficients.values():
                    assert np.linalg.norm(a - a.conj().T, 2) < 1e-14
                approximate_log = sum(coefficients.values())
                exact_unitary = expm(second) @ expm(first)

                pair_angles = np.angle(np.linalg.eigvals(exact_unitary))
                phases = period * np.arange(-(n - 2), n - 1, 2)
                full_angles = np.angle(np.exp(1j * (pair_angles[:, None] - phases)))
                true_clearance = math.pi - np.max(np.abs(full_angles))
                approximate_clearance = (
                    math.pi - np.linalg.norm(approximate_log, 2) - period * (n - 2)
                )
                assert true_clearance >= q - 1e-14
                assert approximate_clearance >= q / 2 - 1e-14
                min_clearance_ratio = min(
                    min_clearance_ratio, true_clearance / q, approximate_clearance / q
                )

                inverse_radius_power = radius ** (-order)
                residual = np.linalg.norm(exact_unitary - expm(-1j * approximate_log), 2)
                assert residual <= disk_budget * q * inverse_radius_power + 1e-16
                max_error_ratio = max(max_error_ratio, residual / (q * inverse_radius_power))
                exact_log = 1j * logm(exact_unitary)
                log_error = np.linalg.norm(exact_log - approximate_log, 2)
                assert log_error <= (math.pi ** 2 / q) * residual + 1e-13
                max_log_ratio = max(max_log_ratio, log_error / inverse_radius_power)

                for theta in np.arange(8) * math.pi / 4:
                    z = radius * np.exp(1j * theta)
                    rest_norm = math.exp(abs(z.imag) * period * (n - 2))
                    full_approximation = sum(
                        z ** powers[0] * a for powers, a in coefficients.items()
                    )
                    error = rest_norm * np.linalg.norm(
                        expm(z * second) @ expm(z * first) - expm(-1j * full_approximation), 2
                    )
                    assert error <= disk_budget * radius * q
                cases += 1

    n = 104
    period = math.pi / n
    assert abs(np.exp(-1j * period * n) + 1) < 1e-14
    print(f"Interacting endpoint and small-action cases checked: {cases}")
    print(f"Smallest angular clearance divided by q: {min_clearance_ratio:.6f}")
    print(f"Largest propagator error divided by q R^-M: {max_error_ratio:.6g}")
    print(f"Largest logarithm error divided by R^-M: {max_log_ratio:.6g}")
    print("The all-up state has eigenvalue -1 in the on-site endpoint case.")


if __name__ == "__main__":
    print(f"NumPy {np.__version__}, SciPy {scipy.__version__}")
    three_qubit_checks()
    endpoint_checks()
