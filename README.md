# Improved Uniform Upper Bounds for the Davenport Constant $C_{53}$ of $C_n^3$

Companion verification repository for:

> **Lluís Eriksson**, *Improved Uniform Upper Bounds for the Davenport Constant $C_{53}$ of $C_n^3$ via Two-Pack Steinitz-Exchange Interpolation, Quadric Multiplicity Absorption, and Eight-Core Saturation* (December 2026).

[![CI](https://github.com/lluiseriksson/davenport-c53-steinitz/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/davenport-c53-steinitz/actions/workflows/ci.yml)

## Main Results (`teorth/optimizationproblems` Constant 53a)

For the normalized Davenport constant $C_{53} := \sup_{n \ge 2} \frac{\mathsf{D}(C_n^3) - 1}{n - 1} \ge 3$, this repository certifies the following uniform upper bounds over **all** integers $n \ge 2$:

| Regime | Previous Best (Xiang, Dec 2026) | This Work | Improvement | Bottleneck $n$ |
| :--- | :---: | :---: | :---: | :---: |
| **Universal slope** $A(p)/p$ ($p \ge 17$) | $355/54 \approx 6.5741$ | **$82283/13122 \approx 6.2706$** | $-0.3035$ | $p \to \infty$ |
| **Purely algebraic** (0 finite searches) | $115/34 \approx 3.3824$ | **$57/17 \approx 3.3529$** | $-0.0294$ | $n = 35$ |
| **Unconditional** (no Reiher/Dickson) | $56/17 \approx 3.2941$ | **$249/76 \approx 3.2763$** | $-0.0178$ | $n = 77$ |
| **Unconditional (full, 0 external axioms)** | $56/17 \approx 3.2941$ | **$62/19 \approx 3.2632$** | $-0.0310$ | $n = 77$ |
| *Xiang conditional* ($\eta(C_5^3) \le 33$) | $233/71 \approx 3.2817$ | *beaten unconditionally* | $-0.0185$ | $n = 77$ vs. $143$ |

*(Note: $C_{53}$ is a uniform effective supremum over all $n \ge 2$; this is distinct from non-effective sufficiently-large-$n$ results such as Gao–Geroldinger–Wang–Zeng 2026 and Han–Zhang 2026.)*

## Repository Layout

- `verify_zero_float.py`: AST-audited `(0, 0, 0)` zero-float exact rational/integer verifier covering all five theorems, all $10{,}970$ pairs $(p, r)$ ($5 \le p \le 503$), all $297$ odd primes $17 \le p < 2000$, exact Dickson quadric & $p = 7$ reserve-and-absorb subcases, exhaustive $C_5^3$ plane profiles and all $330$ saturated $8$-mult-$4$ cores, all $239$ divisors of $720720$ plus $Q \ge 17$, and four negative-control lower-bound witnesses.
- `tests/test_c53.py`: `pytest -W error` test suite (7 tests).
- `lean/`: Standalone pure-`Init` **Lean 4.36.0** formalization (zero Mathlib, `-DwarningAsError=true`, **0 `sorryAx`**, **0 `Classical.choice`**, **0 `native_decide`**):
  - `DavenportC53/Defs.lean`: Concrete $C_n^3$, constructive Freeze–Schmid Proposition 3.1, linear stabilization, inductive method, and $\mathsf{D}(C_n^3) \ge 3n - 2$.
  - `DavenportC53/SteinitzAlgebra.lean`: Theorem 1 parameter invariants, Step 1a exact $i$-cancellation, Case A/B two-pack bounds, equivalence with $\max(18p-29-8r, 19p-36-17r)$, 2-pack bucket lemma, Reiher/BSP eliminations, Dickson rank-3 quadric identities, and $p = 7$ reserve-and-absorb subcases.
  - `DavenportC53/UniversalDk.lean`: Theorem 2 ($\forall p \ge 17$ odd, $\forall k \ge 1$) and local $A(p)$ bounds for $p \in \{2, 3, 5, 7, 11, 13\}$.
  - `DavenportC53/Telescoping.lean`: Theorem 5 all-$n \ge 2$ global telescoping (prime-power stripping, $Q \ge 17$ excess peeling, kernel-`decide` check of all $239$ divisors of $720720$, and strict rational comparisons).
  - `DavenportC53/EtaFiveCert.lean`: Zero-loop SIMD 25-bit/125-bit kernel-`decide` verification of $f(5, 1..3)$, 2D multiplicity-4 profiles, 6-plane pigeonhole, 9-to-2 orbit reduction, saturation of all $8$-mult-$4$ cores in both canonical orbits, and the 32-element Edel negative control.
  - `AuditAxioms.lean`: Prints `#print axioms` for all 16 headline declarations (strictly $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$).
- `paper/`: LaTeX manuscript (`main.tex`, `refs.bib`, `make_figures.py`, vector figures, and compiled `main.pdf`).

## Quick Reproduction

```bash
# 1. Exact-Q zero-float verification & pytest
python3 verify_zero_float.py
pytest -W error -v tests/test_c53.py

# 2. Standalone pure-Init Lean 4.36.0 build & axiom audit
cd lean
lake build
lake env lean AuditAxioms.lean
```

## Formalization Scope

The standalone pure-`Init` Lean 4.36.0 library verifies constructively all sequence-level inductive theorems (Freeze–Schmid, inductive method, linear stabilization), all universal 4-step and all-$n \ge 2$ telescoping theorems, all combinatorial accounting/bucket/quadric inequalities, and all finite $C_5^3$ plane and $8$-core saturation certificates inside Lean's kernel. The polynomial-ring / group-algebra base bounds in $\mathbb{F}_p[C_q^r]$ (Olson's $p$-group theorem, $\mathsf{D}_2$, BSP Lemma 2.1, Reiher's theorem, and the group-ring realizations of Theorems 1 and 3) are proved completely in Sections 2–5 of `paper/main.pdf` and passed as explicit typed hypotheses to `UniversalDk.lean` and `Telescoping.lean`.

## License

MIT License. See [LICENSE](LICENSE).

