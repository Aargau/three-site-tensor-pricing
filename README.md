# Three-Site Arithmetic Tensor Pricing: Local-Class Gluing, Fixed-Height Prime Deletion, and Labeled-Contraction Rigidity

**Author:** Justin Bronder (Corabo Inc., San Jose, CA · `bronder@corabo.com` · [ORCID 0009-0006-0452-8314](https://orcid.org/0009-0006-0452-8314))  
**Date:** December 15, 2026  
**License:** Apache-2.0

Companion verification suite, Lean 4.36.0 component formalization, and technical note ([`paper/three_site_tensor_pricing.pdf`](paper/three_site_tensor_pricing.pdf), source [`paper/three_site_tensor_pricing.tex`](paper/three_site_tensor_pricing.tex)) studying which arithmetic invariants of an integral three-tensor survive evaluation under the spectral price functionals of OpenAI's December 2026 *Arithmetic tensor geometry* and *Simultaneous adelic comparison and arithmetic tensor geometry* framework.

---

## Scope & Hypothesis Boundaries

All logarithms are natural ($\ln$). To keep conditional deductions and unconditional algebra sharply separated:

- **Conditional price and loss claims** ($H(T)$, $P_{\lambda,p}(T)$, $L_p(T,\lambda) = H(T) - P_{\lambda,p}(T)$, $D_p(T) = \lim_{\lambda \downarrow 0} L_p(T,\lambda)/\lambda$, and $\mathcal{D}(T) = \sum_p \mathbb{E} D_p(T)$) take **Hypothesis 2.1** (Definition 1.2, Theorem 1.3, Lemma 2.1, Corollary 2.2, and Proposition 3.5 of OpenAI's December 14, 2026 manuscript *Simultaneous adelic comparison and arithmetic tensor geometry*) as axioms, together with the Gaussian abelian-subgroup cut formula (Appendix A, Theorem A.1 of OpenAI's December 11, 2026 manuscript *Arithmetic tensor geometry*) where explicitly stated in Theorem 2.3(ii).
- **Unconditional algebraic and lattice results** hold over $\mathbb{Z}$, $\mathbb{Z}_{(p)}$, $\mathbb{F}_p$, and $\mathbb{Q}$ independently of the comparison theorem: polynomial conjugacy and minor divisibility of singular divided-power slices (Proposition 2.4(i)), rational basis and norm formulas for $B(C,N)$ and $R_m$ (Theorems 3.2–3.3), $\mathbb{Z}_{(p)}$ row-lattice gluing in a rational orbit (Proposition 4.1), Lagrange four-square norm padding in dimension $29$ (Theorem 4.2(i)), mod-$p$ invertible slice counts, and $\mathbb{Z}_{(p)}$-rigidity of split tensors from labeled nonsingular contraction determinant valuations (Proposition 4.4(i)–(ii)).
- **Computational and formal verification boundaries:** The five Python 3.10+ standard-library scripts in `scripts/` verify exact integer identities, Bareiss determinants, modular slice ranks, and outward-rounded rational formula enclosures without evaluating an oracle for unknown spectral points. The Lean 4.36.0 modules in `ThreeSitePricing/` verify three component analytic and arithmetic arguments (`Chain.lean`, `Rare.lean`, `Padding.lean`) from stated scalar/functional hypotheses rather than axiomatizing the full tensor comparison system.

---

## Summary of Main Results (1-to-1 with `paper/three_site_tensor_pricing.tex`)

| Paper Reference | Hypothesis Scope | Result & Companion Artifact |
|---|---|---|
| **Prop. 2.2 & Thm. 2.3** | Hyp. 2.1 (+ OpenAI ATG Thm. A.1 for $C_m, S_{p^a}, D_{p^a}$) | Large-scale residue-field limit $P_{\infty,p}(\bar{T}) \le P_{\lambda,p}(T) \le H(T)$; exact zero loss $L_p = 0$ at all scales $\lambda > 0$ for $T_N = e_{001}+e_{010}+e_{100}+N e_{111}$, cyclic convolution $C_m$ (all $p$, including $p \mid m$), and truncated polynomial / divided-power multiplication $S_{p^a}, D_{p^a}$ at $p$ (despite strict log asymptotic subrank drop $a h_p < h_{p^a}$ for $a > 1$). Checked in `ThreeSitePricing/Chain.lean`, `scripts/w_and_broad_checks.py`, `scripts/residue_checks.py`. |
| **Prop. 2.4** | Unconditional rank; Hyp. 2.1(ii) unit-edge matrix price | On the singular hyperplane $a_0 = 0$ of shifted divided-power multiplication $T_{n,d}$, $M(a)U = UW$ over $\mathbb{Z}[a_1,\dots,a_{d-1}]$ where $W = M(e_1^*)$ has nonzero block $\operatorname{diag}(n+1,\dots,n+d-1)$; $\max_{a_0=0} \operatorname{rank}_{\mathbb{F}_p} M(a) = d - 1 - (\lfloor (n+d-1)/p\rfloor - \lfloor n/p\rfloor)$ and $\max_{a_0=0, a \in \mathbb{Z}^d} P_{\lambda,p}(M(a)) = \ln\sum_{k=n+1}^{n+d-1} p^{-\lambda v_p(k)}$. Checked across `271,839` singular contractions in `scripts/contraction_checks.py`. |
| **Prop. 3.1 & Thm. 3.2** | Unconditional outer algebra; Hyp. 2.1 prices | Binary hidden-determinant control $T(A), T(B) \in \{0,1\}^{(2d+1)^3}$ with identity flattenings and separation iff $p \mid m$ ($\lambda \ge 1$). Broad three-wire pair $A = B(M,M)$ vs. $B_* = B(M^3,1)$ ($q = M^2(M^2+1), d = q+1$) sharing $\|T\|_F$, $H(T)$, unit flattenings, and all three **unlabeled** primitive edge contraction-loss suprema $h\ln(d/2)$ (while labeled slices such as $e_0^*$ differ), with uniform loss bounds $m_* - w\ln 4 \le L_p(A,\lambda) \le m_* + w\ln(1+2/q)$ ($m_* = \min(t, (w-1)\ln q)$) and unbounded gap $\delta$ driven by $M$. Checked in `scripts/bounds.py` (`scripts/bounds.csv`). |
| **Thm. 3.3** | Unconditional basis; Hyp. 2.1 slopes | Split rank-$d$ family $R_M$ ($d = q+2$, even $q \ge 4$) with rational rank $d$, unit flattenings, unlabeled edge suprema $h\ln d$, and first-order slope bounds $\max(0, 1 - 3e\,d^{-(w-1)/w})a \le D_p(R_M) \le (1 + 3/d)a$ ($a = v_p(M)\ln p$, $1/2 < \ell \le 1$), so $\mathcal{D}(R_M)/\ln M \to 1$ as $d \to \infty$. Rare-letter exponential tail and limit order $(n \to \infty, \lambda \downarrow 0, \tau \downarrow 1/d)$ checked in `ThreeSitePricing/Rare.lean`. |
| **Prop. 3.4** | Hyp. 2.1 + Gelfond–Schneider | $19$-entry binary tensor $Y \in \{0,1\}^{8 \times 8 \times 8}$ on the unit equilateral triangle ($w = 3/2$) has $\mathcal{D}(Y) = (\ln 2)/(3 + 3^{-2/3}) = 0.1991373149702089957\dots$, so $\exp(\mathcal{D}(Y))$ is transcendental (not a rational linear combination of integer logarithms); extends to unit-flattening sums $A_j = R_2 \oplus E^{\oplus j}$. Checked in `scripts/bounds.py`. |
| **Prop. 4.1, Thm. 4.2 & Rem. 4.3** | Unconditional gluing & padding; Hyp. 2.1 losses | $\mathbb{Z}_{(p)}$ row-lattice gluing prescribes feasible local classes independently at finitely many primes within a rational orbit. Four-square norm padding produces eight $29 \times 29 \times 29$ integral tensors $T_m$ ($m \mid 30$) with common squared Frobenius norm `656,118,227,110`, rank $29$, unit flattenings, and unlabeled edge suprema $h\ln 29$, selectively deleting arbitrary subsets of $\{2,3,5\}$ local loss curves while retaining $L_p(T_m, 12) \ge 11525947389/249108103168 > 0.04626$ for $p \mid m$. Checked in `ThreeSitePricing/Padding.lean` and `scripts/check_addendum.py`. |
| **Prop. 4.4** | Unconditional over $\mathbb{Z}_{(p)}$; Hyp. 2.1 corollary | Coordinate-invariant mod-$p$ invertible first-leg slice counts separate $R_m$ ($(p-1)p^{d-1}$) from unimodular shears of $\Delta_S(d)$ ($(p-1)^d$: `134,217,728` vs. `1` at $d=28, p=2$). Agreement of determinant valuations (first-order matrix slopes) on all **labeled** nonsingular $p$-primitive covectors with a matched second-leg unimodular column slice determines the $\mathbb{Z}_{(p)}$-class of split tensors; transposed $128^3$ pencils $K, K'$ prove the second-orientation hypothesis is necessary. |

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
