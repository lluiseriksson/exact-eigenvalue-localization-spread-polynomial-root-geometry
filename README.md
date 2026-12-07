# Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)
**Version:** `v1.0.0`
**License:** Code & Lean 4 formalization under MIT License; manuscript under CC-BY-4.0.

## Overview

This repository provides a self-contained, zero-floating-point, and formally verified algebraic unification of five classical spectral localization and polynomial root geometry pillars through explicit integer sum-of-squares (SOS), cleared-denominator, and telescoping deficit identities:

1. **Sharp Laguerre–Samuelson–Wolkowicz–Styan Trace Deficits (All $N \ge 2$):** Exact outer Samuelson SOS equality characterization, cleared inner Wolkowicz–Styan upper and lower bounds, Bhatia–Davis variance envelopes, and Mirsky two-point real spread identities.
2. **Geršgorin Discs, Brauer–Cassini Ovals, and Ostrowski–Brualdi Lemniscates:** Exact Cassini-vs-Geršgorin axial shrinkage gap $2R(c-R)$, strict 3-cycle Ostrowski AM–GM deficit, Brualdi $3\times 3$ cycle lemniscate vs Geršgorin containment, and centroid inclusion factor $64/27$.
3. **Mirsky–Bendixson–Hirsch–Henrici Normal-Departure Spread Geometry (All $N$):** Exact orthogonal Frobenius Hermitian/skew-Hermitian decomposition, complex-eigenvalue Mirsky–Henrici spread deficit with explicit squared departure from normality $\Delta \ge 0$, Bendixson–Hirsch skew-Frobenius imaginary bound, Schur $\operatorname{tr}(A^2) \le \|A\|_F^2$ deficit, and exact $2\times 2$ gap $2(b-c)^2$.
4. **Eneström–Kakeya, Cauchy, and Fujiwara Polynomial Zero-Radius Deficits (All $d \ge 1$):** Exact telescoping Eneström–Kakeya deficit, cleared-denominator scaled annulus law, Cauchy geometric-series deficit, Fujiwara binary telescoping law $\sum_{k=1}^{d-1} 2^{d-k} + 2 = 2^d$, and exact Cauchy-vs-Fujiwara crossover family $Q_\beta(z) = z^4 - \beta z^3 - 1$ at $\beta^* = 1$ ($R_C(1) = R_F(1) = 2$).
5. **Companion-Matrix Bridge and Universal Newton–Maclaurin Log-Concavity SOS:** Column Geršgorin-to-Cauchy companion bridge, all-$N$ boundary ($k=1$) and dual ($k=N-1$) Newton–Maclaurin SOS identities, cubic 3-square SOS, and an explicit **quartic ($N=4$) interior $k=2$ 15-square SOS identity** valid over *all* real roots (positive, zero, or negative) without division.

## Verification Artifacts

| Artifact | Engine | Scope |
| :--- | :--- | :--- |
| `lean/EigenvalueLocalizationRootGeometry.lean` | Lean `4.36.0` (zero Mathlib, `-DwarningAsError=true`) | **26/26** formally proved theorems (`0 sorry`, core axioms only) |
| `lean/AuditAxioms.lean` | Lean `4.36.0` | 1:1 `#print axioms` audit for all 26 theorems |
| `scripts/verify_zero_float.py` | SymPy (exact `Integer`/`Rational`) + hardened AST float audit | Exact symbolic verification (`ZERO_FLOAT_AST_CLEAN`, 0 violations) |
| `tests/test_localization_geometry.py` | `pytest` | 6/6 independent exact test suites |
| `scripts/compute_fig1_coords.py` | `mpmath` (`mp.dps = 35`) | High-precision 35-digit Figure 1 coordinate generator (separated from exact proofs) |
| `paper/main.tex` | `pdflatex` + `bibtex` | Publication-grade A4 manuscript (`0` warnings, `0` badboxes) |

## Quick Reproduction

```bash
# 1. Exact zero-float symbolic verification & unit tests
python scripts/verify_zero_float.py
pytest -v tests/test_localization_geometry.py

# 2. Standalone Lean 4.36.0 verification (zero external dependencies)
cd lean
lake build
lake env lean AuditAxioms.lean

# 3. High-precision 35-digit Figure 1 coordinates
cd ..
python scripts/compute_fig1_coords.py
```

## AI Assistance Disclosure

Parts of the exploratory symbolic discovery, Lean 4 proof engineering, and manuscript typesetting were assisted by Google Antigravity; every theorem statement, proof, symbolic check, and citation was mechanically verified by Lean `4.36.0` (`AuditAxioms.lean`), exact zero-float SymPy scripts, and independent literature inspection.
