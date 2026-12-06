#!/usr/bin/env python3
"""Finite checks of Supplement C. Run from the repository with NumPy installed."""

from decimal import Decimal, localcontext
from math import ceil, log2, pi

import numpy as np

from verify_pulses import diagonal_phases, pi_decimal, replay_word, rotation_word, sin_cos


PAULI = {
    "I": np.eye(2, dtype=complex),
    "X": np.array([[0, 1], [1, 0]], dtype=complex),
    "Y": np.array([[0, -1j], [1j, 0]], dtype=complex),
    "Z": np.diag([1, -1]).astype(complex),
}


def pauli_matrix(n, factors):
    """Use site zero for the least significant bit in the state index."""
    result = np.array([[1]], dtype=complex)
    for site in reversed(range(n)):
        result = np.kron(result, PAULI[factors.get(site, "I")])
    return result


def commutator(a, b):
    return a @ b - b @ a


def hermitian_propagator(a):
    energies, vectors = np.linalg.eigh(a)
    return (vectors * np.exp(-1j * energies)) @ vectors.conj().T


def grouped_block_eigenvectors(u, n):
    dim = 1 << n
    full = dim - 1
    groups = []
    for left in range(dim // 2):
        indices = [left, full ^ left]
        eigenvalues, vectors = np.linalg.eig(u[np.ix_(indices, indices)])
        for eigenvalue, vector in zip(eigenvalues, vectors.T):
            lifted = np.zeros(dim, dtype=complex)
            lifted[indices] = vector
            for representative, basis in groups:
                if abs(eigenvalue - representative) < 1e-11:
                    basis.append(lifted)
                    break
            else:
                groups.append((eigenvalue, [lifted]))
    return groups


def check_degenerate_lifts(n, delta):
    dim = 1 << n
    full = dim - 1
    angles = np.array([pi - 2 * pi * s.bit_count() / n for s in range(dim)])
    phases = np.exp(-1j * angles)
    flip = np.eye(dim)[:, ::-1]
    u = phases[:, None] * (np.cos(delta) * np.eye(dim) - 1j * np.sin(delta) * flip)
    groups = grouped_block_eigenvectors(u, n)
    expected_angles = np.arccos(np.cos(delta) * np.cos(angles[:dim // 2]))
    expected = np.sort(np.concatenate((expected_angles, -expected_angles)))
    actual = np.sort(np.array([np.angle(value) for value, basis in groups for _ in basis]))
    np.testing.assert_allclose(actual, expected, rtol=0, atol=2e-12)
    for sign in (1, -1):
        cat = np.zeros(dim)
        cat[[0, full]] = [1 / np.sqrt(2), sign / np.sqrt(2)]
        phase = -np.exp(-1j * sign * delta)
        matching = [basis for value, basis in groups if abs(value - phase) < 1e-11]
        assert len(matching) == 1 and len(matching[0]) == 1
        np.testing.assert_allclose(u @ cat, phase * cat, rtol=0, atol=2e-12)

    rng = np.random.default_rng(20261206 + n)
    a = np.zeros_like(u)
    for value, basis in groups:
        vectors = np.column_stack(basis)
        multiplicity = len(basis)
        # Rotate independent integer lifts within each degenerate eigenspace.
        entries = rng.normal(size=(multiplicity, multiplicity))
        entries = entries + 1j * rng.normal(size=entries.shape)
        rotation, _ = np.linalg.qr(entries)
        lifted_vectors = vectors @ rotation
        lifts = -np.angle(value) + 2 * pi * (np.arange(multiplicity) - 1)
        a += (lifted_vectors * lifts) @ lifted_vectors.conj().T

    exponent_error = np.max(np.abs(hermitian_propagator(a) - u))
    endpoint_error = abs(a[0, 0] - a[full, full])
    assert exponent_error < 2e-12 and endpoint_error < 2e-12
    different_blocks = 1 - np.eye(dim) - flip
    mixed_entry = np.max(np.abs(a * different_blocks))
    assert mixed_entry > 0.1

    edge_values = []
    commutator_values = []
    before = 0
    for site in range(n):
        after = before | (1 << site)
        x = pauli_matrix(n, {site: "X"})
        edge_values.append((u.conj().T @ x @ u - x)[before, after].imag)
        commutator_values.append((1j * commutator(a, x))[before, after].imag)
        before = after

    expected_edge = np.sin(2 * pi / n) * np.cos(2 * delta)
    np.testing.assert_allclose(edge_values, expected_edge, rtol=0, atol=2e-12)
    telescope_error = abs(sum(commutator_values))
    assert telescope_error < 2e-12
    print(
        f"N={n}: max multiplicity={max(len(basis) for _, basis in groups)}, "
        f"largest lift entry across blocks={mixed_entry:.4f}, "
        f"exponent error={exponent_error:.2e}, telescope error={telescope_error:.2e}, "
        f"oriented edge={expected_edge:.9f}"
    )


def check_commutator_remainder():
    n = 4
    kappa = 0.37
    terms = [{site: "Y" if site % 2 else "Z"} for site in range(n)]
    terms += [{site: "Z", site + 1: "X"} for site in range(n - 1)]
    coefficients = [0.14, -0.08, 0.17, -0.11, 0.21, -0.18, 0.16]
    a = 9 * pi * np.eye(1 << n, dtype=complex)
    for factors, coefficient in zip(terms, coefficients):
        a += coefficient * pauli_matrix(n, factors)

    b_kappa = max(
        sum(abs(c) * np.exp(kappa * len(f)) for f, c in zip(terms, coefficients) if s in f)
        for s in range(n)
    )
    m_kappa_n = max(m * np.exp(-kappa * m) for m in range(1, n + 1))
    u = hermitian_propagator(a)
    maximum_remainder_ratio = 0.0
    maximum_support_ratio = 0.0
    for site in range(n):
        x = pauli_matrix(n, {site: "X"})
        first = commutator(a, x)
        second_norm = np.linalg.norm(commutator(a, first), ord=2)
        remainder = np.linalg.norm(u.conj().T @ x @ u - x - 1j * first, ord=2)
        maximum_remainder_ratio = max(maximum_remainder_ratio, 2 * remainder / second_norm)
        maximum_support_ratio = max(
            maximum_support_ratio, second_norm / (4 * m_kappa_n * b_kappa**2)
        )

    assert maximum_remainder_ratio <= 1 + 2e-12
    assert maximum_support_ratio <= 1 + 2e-12
    print(
        f"Remainder/bound={maximum_remainder_ratio:.9f}, "
        f"double commutator/support bound={maximum_support_ratio:.9f}"
    )


def complex_product(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def check_pulse_word(n):
    with localcontext() as context:
        context.prec = 110
        zero, one = Decimal(0), Decimal(1)
        d = ceil(log2(n - 1))
        slots = 5**d
        x = Decimal("3.35")
        pi_value = pi_decimal()
        # A normalized copy of exp(-1/(v(1-v))) with v=2u-1/2 on (0,1)
        # is supported in [1/4,3/4] and has maximum at most 6*exp(1/2)<10.
        g_bound = Decimal(10)
        tau = x / (n * slots)  # J=1
        rho = min(one / 8, (1 - pi_value / x) * tau * (-(Decimal(n).ln()**2)).exp() / g_bound)
        delta = 4 * (rho / 4)**(2**d)
        word = rotation_word("X" * n, delta)
        maximum_angle = max(abs(pulse.angle) for pulse in word)
        assert len(word) <= slots and maximum_angle <= rho
        for pulse in word:
            support = [i for i, factor in enumerate(pulse.pauli) if factor != "I"]
            assert 1 <= len(support) <= 2 and support[-1] - support[0] <= 1

        dim = 1 << n
        phases = diagonal_phases([pi_value / n] * n)
        # The interaction-picture pulse word acts before multiplication by D.
        pulse_matrix = replay_word(word, [(one, zero)] * dim)
        sine, cosine = sin_cos(delta)
        error = zero
        for row, phase in enumerate(phases):
            for column in range(dim):
                if column == row:
                    target = (cosine, zero)
                elif column == dim - 1 - row:
                    target = (zero, -sine)
                else:
                    target = (zero, zero)
                actual = complex_product(phase, pulse_matrix[row][column])
                expected = complex_product(phase, target)
                error = max(error, *(abs(a - b) for a, b in zip(actual, expected)))

        scaled_error = error / delta
        assert scaled_error < Decimal("1e-42")
        print(
            f"N={n}: pulses={len(word)}/{slots}, "
            f"max angle/rho={maximum_angle / rho:.4f}, delta={delta:.3E}, "
            f"max component error/delta={scaled_error:.2E}"
        )


def main():
    print("Moderate-angle spectral, branch, and edge checks (delta=0.07)")
    for n in (4, 5, 6):
        check_degenerate_lifts(n, 0.07)
    print("Declared-support commutator and remainder checks")
    check_commutator_remainder()
    print("110-digit pulse replay at the specified tiny splitting (x=3.35)")
    for n in (4, 5, 6):
        check_pulse_word(n)
    print("All finite homogeneous-drive checks passed.")


if __name__ == "__main__":
    main()
