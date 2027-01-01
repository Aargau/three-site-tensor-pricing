# Three-Site Arithmetic Tensor Pricing: Local-Class Gluing, Fixed-Height Prime Deletion, and Labeled-Contraction Rigidity

**Author:** Justin Bronder (Corabo Inc., San Jose, CA · `bronder@corabo.com` · [ORCID 0009-0006-0452-8314](https://orcid.org/0009-0006-0452-8314))  
**Date:** December 15, 2026 (revised December 31, 2026: prior-work citation added for Proposition 2.2)  
**License:** Apache-2.0

Companion verification suite, Lean 4.36.0 component formalization, and technical note ([`paper/three_site_tensor_pricing.pdf`](paper/three_site_tensor_pricing.pdf), source [`paper/three_site_tensor_pricing.tex`](paper/three_site_tensor_pricing.tex)) studying which arithmetic invariants of an integral three-tensor survive evaluation under the spectral price functionals of OpenAI's December 2026 *Arithmetic tensor geometry* and *Simultaneous adelic comparison and arithmetic tensor geometry* framework.

---

## Scope & Hypothesis Boundaries

All logarithms are natural (`ln`). To keep conditional deductions and unconditional algebra sharply separated:

- **Conditional price and loss claims** — covering $H(T)$, $P_{\lambda,p}(T)$, $L_p(T,\lambda) = H(T) - P_{\lambda,p}(T)$, $D_p(T) = \lim_{\lambda \downarrow 0} L_p(T,\lambda)/\lambda$, and $\mathcal{D}(T) = \sum_p \mathbb{E} D_p(T)$ — take **Hypothesis 2.1** (Definition 1.2, Theorem 1.3, Lemma 2.1, Corollary 2.2, and Proposition 3.5 of OpenAI's December 14, 2026 manuscript *Simultaneous adelic comparison and arithmetic tensor geometry*) as axioms, together with the Gaussian abelian-subgroup cut formula (Appendix A, Theorem A.1 of OpenAI's December 11, 2026 manuscript *Arithmetic tensor geometry*) where explicitly stated in Theorem 2.3(ii).
- **Unconditional algebraic and lattice results** hold over $\mathbb{Z}$, $\mathbb{Z}_{(p)}$, $\mathbb{F}_p$, and $\mathbb{Q}$ independently of the comparison theorem: polynomial conjugacy and minor divisibility of singular divided-power slices (Proposition 2.4(i)), rational basis and norm formulas for $B(C,N)$ and $R_m$ (Theorems 3.2–3.3), $\mathbb{Z}_{(p)}$ row-lattice gluing in a rational orbit (Proposition 4.1), Lagrange four-square norm padding in dimension $29$ (Theorem 4.2(i)), modulo $p$ invertible slice counts, and $\mathbb{Z}_{(p)}$ rigidity of split tensors from labeled nonsingular contraction determinant valuations (Proposition 4.4(i)–(ii)).
- **Computational and formal verification boundaries:** The five Python 3.10+ standard-library scripts in `scripts/` verify exact integer identities, Bareiss determinants, modular slice ranks, and outward-rounded rational formula enclosures without evaluating an oracle for unknown spectral points. The Lean 4.36.0 modules in `ThreeSitePricing/` verify three component analytic and arithmetic arguments (`Chain.lean`, `Rare.lean`, `Padding.lean`) from stated scalar/functional hypotheses rather than axiomatizing the full tensor comparison system.

---

## Main Results Index (1-to-1 with `paper/three_site_tensor_pricing.tex`)

| Paper Section | Hypothesis Scope | Topic | Companion Artifact |
|---|---|---|---|
| **Prop. 2.2 & Thm. 2.3** | Hyp. 2.1 (+ OpenAI ATG Thm. A.1) | Residue-field limit & zero-loss families | `ThreeSitePricing/Chain.lean`, `scripts/w_and_broad_checks.py`, `scripts/residue_checks.py` |
| **Prop. 2.4** | Unconditional rank; Hyp. 2.1(ii) matrix price | Divided-power second-leg singular slices | `scripts/contraction_checks.py` |
| **Prop. 3.1 & Thm. 3.2** | Unconditional algebra; Hyp. 2.1 prices | Hidden-determinant control & broad three-wire pair | `scripts/residue_checks.py`, `scripts/bounds.py`, `scripts/bounds.csv` |
| **Thm. 3.3** | Unconditional basis; Hyp. 2.1 slopes | Split rank $d$ family $R_M$ & first-order slope | `ThreeSitePricing/Rare.lean`, `scripts/w_and_broad_checks.py` |
| **Prop. 3.4** | Hyp. 2.1 + Gelfond–Schneider | Transcendence of $\exp(\mathcal{D}(T))$ | `scripts/bounds.py` |
| **Prop. 4.1, Thm. 4.2 & Rem. 4.3** | Unconditional gluing/padding; Hyp. 2.1 losses | $\mathbb{Z}_{(p)}$ lattice gluing & dim-29 prime deletion | `ThreeSitePricing/Padding.lean`, `scripts/check_addendum.py` |
| **Prop. 4.4** | Unconditional over $\mathbb{Z}_{(p)}$; Hyp. 2.1 corollary | Modulo $p$ slice counts & labeled contraction rigidity | `scripts/check_addendum.py` |

### Detailed Theorem Statements

1. **Residue-field limit and zero-loss three-site families (Proposition 2.2 & Theorem 2.3):** Sending $\lambda \to \infty$ yields an ordinary characteristic $p$ spectral functional satisfying $P_{\infty,p}(\bar{T}) \le P_{\lambda,p}(T) \le H(T)$. This limit is prior work by OpenAI: it is the residue-field functional of Lemma 4.3 of *The extended Riemann hypothesis for Dedekind zeta functions* (released December 12, 2026), restated here in the normalization of Hypothesis 2.1. Exact zero loss $L_p = 0$ holds at every scale $\lambda > 0$ for $W$ perturbations $T_N = e_{001} + e_{010} + e_{100} + N e_{111}$, cyclic convolution $C_m$ at all primes $p$ (including $p \mid m$), and truncated polynomial or divided-power multiplication $S_{p^a}, D_{p^a}$ at $p$ — even though the log asymptotic subrank drops strictly ($a h_p < h_{p^a}$ for all $a > 1$).
2. **Divided-power singular contractions (Proposition 2.4):** On the singular hyperplane $a_0 = 0$ of shifted divided-power multiplication $T_{n,d}$, polynomial conjugacy $M(a)U = UW$ holds over $\mathbb{Z}[a_1,\dots,a_{d-1}]$ where $W = M(e_1^*)$ has nonzero diagonal block $\mathrm{diag}(n+1,\dots,n+d-1)$. Consequently,

   $$
   \max_{a_0 = 0} \mathrm{rank}_{\mathbb{F}_p} M(a) = d - 1 - \left(\left\lfloor \frac{n+d-1}{p} \right\rfloor - \left\lfloor \frac{n}{p} \right\rfloor\right), \qquad \max_{a \in \mathbb{Z}^d,\; a_0 = 0} P_{\lambda,p}(M(a)) = \ln \sum_{k=n+1}^{n+d-1} p^{-\lambda v_p(k)}.
   $$

3. **Hidden-determinant control and broad three-wire matched pair (Proposition 3.1 & Theorem 3.2):** Binary tensors $T(A), T(B) \in \{0,1\}^{(2d+1)^3}$ with full identity minors in all three outer flattenings still separate strictly when $p \mid m$ and $\lambda \ge 1$. For $q = M^2(M^2+1)$ and $d = q+1$, the broad three-wire pair $A = B(M,M)$ and $B_* = B(M^3,1)$ share $\lVert T \rVert_F$, $H(T)$, unit flattenings, and all three **unlabeled** primitive edge contraction-loss suprema $h\ln(d/2)$ (while labeled slices such as $e_0^*$ differ), yet satisfy $m_* - w\ln 4 \le L_p(A,\lambda) \le m_* + w\ln(1+2/q)$ for $m_* = \min(t, (w-1)\ln q)$ with an unbounded three-site price gap $\delta$ driven by $M$.
4. **Split rank $d$ family and asymptotic first-order slope (Theorem 3.3):** For even $q \ge 4$ and $d = q + 2$, $R_M$ has rational rank $d$, unit flattenings, unlabeled edge contraction suprema $h\ln d$, and first-order slope bounds (for $1/2 < \ell \le 1$ and $a = v_p(M)\ln p$)

   $$
   \max\bigl(0,\; 1 - 3e\, d^{-(w-1)/w}\bigr)\, a \;\le\; D_p(R_M) \;\le\; \left(1 + \frac{3}{d}\right) a,
   $$

   so $\mathcal{D}(R_M)/\ln M \to 1$ as $d \to \infty$.

5. **Transcendence of $\exp(\mathcal{D}(T))$ (Proposition 3.4):** The 19-entry binary tensor $Y \in \{0,1\}^{8 \times 8 \times 8}$ on the unit equilateral triangle ($w = 3/2$) has

   $$
   \mathcal{D}(Y) = \frac{\ln 2}{3 + 3^{-2/3}} = 0.1991373149702089957\dots,
   $$

   so $\exp(\mathcal{D}(Y))$ is transcendental by Gelfond–Schneider (refuting rational-coefficient integer-logarithm rules); the family $A_j = R_2 \oplus E^{\oplus j}$ extends this to tensors with unit Smith factors in all three flattenings.

6. **Unconditional $\mathbb{Z}_{(p)}$ row-lattice gluing and dimension-29 prime deletion (Proposition 4.1, Theorem 4.2 & Remark 4.3):** Feasible $\mathbb{Z}_{(p)}$ local classes can be prescribed independently at finitely many primes within a fixed rational orbit. Combining $R_m$ with Lagrange four-square norm padding produces eight $29 \times 29 \times 29$ integral tensors $T_m$ (for $m \mid 30$) sharing common squared Frobenius norm `656,118,227,110`, rational rank $29$, unit flattenings, and unlabeled edge suprema $h\ln 29$, while selectively deleting arbitrary subsets of $\{2,3,5\}$ local loss curves and retaining $L_p(T_m, 12) \ge 11525947389 / 249108103168 > 0.04626$ for every $p \mid m$.
7. **Modulo $p$ slice counts and labeled contraction rigidity (Proposition 4.4):** Coordinate-invariant modulo $p$ invertible first-leg slice counts separate $R_m$ — giving $(p-1)p^{d-1}$ invertible slices — from unimodular shears of $\Delta_S(d)$, which give $(p-1)^d$ (`134,217,728` vs. `1` out of `268,435,455` at $d = 28, p = 2$). Agreement of determinant valuations (first-order matrix slopes) on all **labeled** nonsingular primitive covectors with a matched second-leg unimodular column slice determines the $\mathbb{Z}_{(p)}$ class of split tensors; transposed $128 \times 128 \times 128$ pencils $K, K'$ show the second-orientation condition is necessary.

---

## Repository Layout

```text
paper/
  three_site_tensor_pricing.tex   # Single authoritative LaTeX manuscript (amsart)
  three_site_tensor_pricing.pdf   # Compiled PDF preprint
scripts/
  bounds.py                       # Outward-rounded rational enclosures (Table 2), 19-ones slope, wire shears
  bounds.csv                      # Reference CSV emitted by `python -I -B scripts/bounds.py --csv`
  w_and_broad_checks.py           # 81 W-overlap identities, 17,092 residue covectors, 15 balanced R_M expansions
  check_addendum.py               # Exhaustive mod-p slice counts and 8 dim-29 norm-656,118,227,110 padded tensors
  residue_checks.py               # Lucas base-p factorization, subrank entropies, dim-4609 binary hidden-det control
  contraction_checks.py           # 271,839 singular divided-power contractions and 450 minor-gcd divisibility tests
ThreeSitePricing/
  Chain.lean                      # Strip.finite_chain, Strip.tile_lower, Strip.sharp_triangles
  Rare.lean                       # Rare.count_of_moment, Rare.price_lower, Rare.slope_upper
  Padding.lean                    # Padding.height_match, Padding.common_value, Padding.loss_bound
ThreeSitePricing.lean             # Root Lean library import
Verify.lean                       # `#guard_msgs in #print axioms` audit (standard axioms only, 0 sorry, 0 native_decide)
lakefile.toml                     # Portable Lean 4 package configuration
lean-toolchain                    # leanprover/lean4:v4.36.0
```

---

## Quick Verification

### 1. Python 3.10+ Verification Suite (Standard Library Only)

```bash
python -I -B scripts/bounds.py
python -I -B scripts/w_and_broad_checks.py
python -I -B scripts/check_addendum.py
python -I -B scripts/residue_checks.py
python -I -B scripts/contraction_checks.py
```

### 2. Lean 4.36.0 Component Verification

```bash
lake exe cache get
lake build ThreeSitePricing Verify
```
