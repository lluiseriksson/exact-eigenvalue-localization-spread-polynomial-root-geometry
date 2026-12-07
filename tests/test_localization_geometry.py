"""Exact symbolic and high-precision pytest suite for Eigenvalue Localization,
Matrix Spread, and Polynomial Root Geometry.
"""
from __future__ import annotations

import itertools
import pathlib
import sys

import sympy as sp

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_audit() -> None:
    res = vzf.audit_zero_float_ast(ROOT / "scripts" / "verify_zero_float.py")
    assert res["status"] == "ZERO_FLOAT_AST_CLEAN"
    assert res["violations"] == 0


def test_laguerre_samuelson_wolkowicz_styan_and_grids() -> None:
    res = vzf.verify_laguerre_samuelson_wolkowicz_styan()
    assert res["samuelson_outer_sos_exact"] is True
    assert res["wolkowicz_styan_inner_exact"] is True
    assert res["mirsky_two_point_sos_exact"] is True

    # Exhaustive finite-grid verification for N = 2, 3, 4 on {-2, -1, 0, 1, 3}
    grid = [sp.Integer(-2), sp.Integer(-1), sp.Integer(0), sp.Integer(1), sp.Integer(3)]
    for N in (2, 3, 4):
        for tup in itertools.product(grid, repeat=N):
            S = sum(tup)
            mu = sp.Rational(S, N)
            sig2 = sum((x - mu) ** 2 for x in tup) / N
            xmin, xmax = min(tup), max(tup)
            # Outer Samuelson bound for every coordinate
            for xk in tup:
                assert (xk - mu) ** 2 <= (N - 1) * sig2
            # Inner Wolkowicz-Styan bounds
            assert sig2 <= (N - 1) * (xmax - mu) ** 2
            assert sig2 <= (N - 1) * (mu - xmin) ** 2
            # Mirsky 2-point spread bound
            assert (xmax - xmin) ** 2 <= 2 * N * sig2


def test_gershgorin_brauer_ostrowski_brualdi() -> None:
    res = vzf.verify_gershgorin_brauer_ostrowski_brualdi()
    assert res["cassini_axial_shrink_gap"] == "2*R*(c - R)"
    assert res["ostrowski_am_gm_gap_1_9"] == 64

    # Verify Cassini oval strictly beats Gershgorin union at the inner axial midpoint region
    c, R = sp.Integer(10), sp.Integer(7)
    x_G = c - R  # = 3
    x_C_sq = c**2 - R**2  # = 51 > 9 = x_G^2
    assert x_C_sq - x_G**2 == 2 * R * (c - R) == 42


def test_mirsky_bendixson_henrici_exact() -> None:
    res = vzf.verify_mirsky_bendixson_henrici()
    assert res["frobenius_HK_split_exact"] is True
    assert res["M3_henrici_delta"] == 1
    assert res["M3_bendixson_imag_sq_bound"] == "37/4"

    # Degenerate symmetric matrix check: ||A||_F^2 = tr(A^2), ||K||_F^2 = 0
    S3 = sp.Matrix([[1, 2, -1], [2, 3, 4], [-1, 4, 5]])
    frob_S = sum(S3[i, j] ** 2 for i in range(3) for j in range(3))
    assert frob_S == (S3 * S3).trace()


def test_enestrom_kakeya_cauchy_fujiwara() -> None:
    res = vzf.verify_enestrom_kakeya_cauchy_fujiwara()
    assert res["verified_degrees"] == [1, 2, 3, 4, 5, 6]

    # Verify Enestrom-Kakeya on P(z) = 1 + 2z + 3z^2 + 5z^3 (all roots in |z| <= 1, and in annulus [1/2, 3/5]?)
    # Ratio bounds: a0/a1 = 1/2, a1/a2 = 2/3, a2/a3 = 3/5 => all roots in [1/2, 2/3]!
    z = sp.Symbol("z")
    P = 5 * z**3 + 3 * z**2 + 2 * z + 1
    roots = sp.nroots(P, n=35)
    for rt in roots:
        mod = abs(rt)
        assert sp.Rational(1, 2) <= mod <= sp.Rational(2, 3)


def test_companion_and_newton_maclaurin_mixed_signs() -> None:
    res = vzf.verify_companion_and_newton_maclaurin()
    assert res["quartic_15sq_k2_sos_exact"] is True
    assert res["quartic_6sq_k3_sos_exact"] is True

    # Verify Newton-Maclaurin on mixed-sign and zero-containing real roots (where positive-only proofs fail!)
    for roots in (
        (-5, -1, 2, 7),
        (-3, 0, 0, 4),
        (-4, -2, -1, 0),
        (1, 1, 1, 1),
    ):
        r1, r2, r3, r4 = (sp.Integer(v) for v in roots)
        e1 = r1 + r2 + r3 + r4
        e2 = r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4
        e3 = r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4
        e4 = r1 * r2 * r3 * r4
        E1, E2, E3, E4 = e1 / 4, e2 / 6, e3 / 4, e4
        assert E1**2 >= E2
        assert E2**2 >= E1 * E3
        assert E3**2 >= E2 * E4
