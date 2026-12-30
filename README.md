# Erdős Problem 256 — Atkinson's Upper Bound and the Erdős–Szekeres Limit

Lean 4 formalization of two classical theorems from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/256.lean`):

1. **Atkinson's Upper Bound (1961)** (`Erdos256.erdos_256.variants.atkinson`):
   $$\log f(n) \ll n^{1/2} \log n.$$
2. **Erdős–Szekeres Limit (1959)** (`Erdos256.erdos_256.variants.nthRoot_tendsto`):
   $$\lim_{n \to \infty} f(n)^{1/n} = 1.$$

Both proofs are completely self-contained over Mathlib (`leanprover/lean4:v4.36.0`), with **0 `sorry`**, **0 warnings**, and strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 1. Target Theorem Statements

For integers $1 \le a_1 \le \cdots \le a_n$, define the supremum norm on the unit circle and its infimum over all monotone positive $n$-tuples:

```lean
notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

noncomputable def supNorm {n : ℕ} (a : Fin n → ℕ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖∏ i, (1 - z ^ a i)‖) '' sphere (0 : ℂ) 1)

noncomputable def f (n : ℕ) : ℝ :=
  sInf {M | ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ Monotone a ∧ M = supNorm a}

theorem erdos_256.variants.atkinson :
    (fun n ↦ log (f n)) ≪ (fun n ↦ (n : ℝ) ^ (1 / 2 : ℝ) * log n)

theorem erdos_256.variants.nthRoot_tendsto :
    Tendsto (fun n : ℕ ↦ f n ^ (1 / (n : ℝ))) atTop (nhds 1)
```

## 2. Mathematical Background & Proof Strategy

In 1959, Erdős and Szekeres studied the extremal quantity $f(n) = \inf_{1 \le a_1 \le \cdots \le a_n} \max_{|z|=1} \left|\prod_{i=1}^n (1 - z^{a_i})\right|$, proving that $\lim_{n \to \infty} f(n)^{1/n} = 1$. In 1961, F. V. Atkinson strengthened the upper bound to $\log f(n) \ll n^{1/2} \log n$.

Our formalization establishes both results from first principles in four clean stages:

1. **Lower bound $f(n) \ge 1$ (`one_le_f`)**: For any $1 \le a_1 \le \cdots \le a_n$, the polynomial $Q(z) = \prod_{i=1}^n (1 - z^{a_i})$ has constant term $Q(0) = 1$. By Parseval's identity on the unit circle (`sum_sq_norm_coeff_eq_circleAverage`),
   $$1 = |Q(0)|^2 \le \sum_j |\text{coeff}_j(Q)|^2 = \frac{1}{2\pi} \int_0^{2\pi} |Q(e^{i\theta})|^2 \, d\theta \le (\operatorname{supNorm} a)^2,$$
   giving $1 \le f(n)$ for every $n \in \mathbb{N}$.
2. **Radial damping & Fejér positivity (`fejer_prod_le`)**: For $|w| = 1$ and $r \in (0, 1)$, elementary algebra gives $r |1 - w|^2 \le |1 - r w|^2$, whence $\log|1 - w| \le -\frac{1}{2}\log r + \log|1 - r w|$. Expanding $-\log|1 - r z^k| = \sum_{m \ge 1} \frac{r^m}{m}\operatorname{Re}(z^{km})$ and weighting by $c_k = p + 1 - k$ for $1 \le k \le p$, the Fejér kernel identity
   $$0 \le \left|\sum_{j=0}^p u^j\right|^2 = (p + 1) + 2 \sum_{k=1}^p (p + 1 - k)\operatorname{Re}(u^k) \quad (|u| = 1)$$
   forces $\sum_{k=1}^p (p + 1 - k)\operatorname{Re}(z^{mk}) \ge -\frac{p+1}{2}$ for every $m \ge 1$. Choosing $r = 1 - 1/p$ ($p \ge 2$) yields
   $$\prod_{k=1}^p |1 - z^k|^{p + 1 - k} \le \exp\!\left(\frac{p + 1}{2}(1 + \log p)\right).$$
3. **Explicit monotone exponent sequence (`f_le_exp_atkinson`)**: For $n \ge 6$, set $p = \lfloor\sqrt{2n}\rfloor - 1 \ge 2$ and $\text{rem} = n - \frac{p(p+1)}{2} \le 2p + 2$. Form the monotone list `fejerList p rem` consisting of $\text{rem}$ copies of $1$ followed by $p + 1 - k$ copies of $k$ ($1 \le k \le p$). Bounding $|1 - z|^{\text{rem}} \le 2^{\text{rem}}$ gives $f(n) \le \exp(6\sqrt{n}\log n)$, immediately proving `erdos_256.variants.atkinson`.
4. **Erdős–Szekeres limit (`erdos_256.variants.nthRoot_tendsto`)**: Combining $0 \le \frac{\log f(n)}{n} \le \frac{6\sqrt{n}\log n}{n} = \frac{12 \log\sqrt{n}}{\sqrt{n}} \to 0$ with continuity of $\exp$ at $0$ yields $f(n)^{1/n} = \exp(\log f(n)/n) \to 1$.

## 3. Upstream Alignment & Statement Fidelity

| Upstream Theorem | Upstream File & Commit | Alignment Status | Notes |
| --- | --- | --- | --- |
| `Erdos256.erdos_256.variants.atkinson` | `FormalConjectures/ErdosProblems/256.lean` (`384a0d0e79b08027ae992a3feda8fa75c794806a`) | **EXACT** | Exact type, namespace, and definitions (`supNorm`, `f`, `≪`). |
| `Erdos256.erdos_256.variants.nthRoot_tendsto` | `FormalConjectures/ErdosProblems/256.lean` (`384a0d0e79b08027ae992a3feda8fa75c794806a`) | **EXACT** | Exact type, namespace, and definitions (`supNorm`, `f`). |

## 4. Relation to Prior Palomar Formalizations

Other variants in `FormalConjectures/ErdosProblems/256.lean` have prior entries in the Palomar Registry (`PALOMAR-2026-12-21-000013` covering `belov_konyagin` / `odlyzko`, and `PALOMAR-2026-12-25-000074` / `PALOMAR-2026-12-25-000136` covering `sqrt_two_mul_lt_f`). This repository intentionally excludes `erdos_256` and those variants, targeting **only** the previously unclaimed pair `erdos_256.variants.atkinson` and `erdos_256.variants.nthRoot_tendsto`.

## 5. Repository Structure

```text
.
├── Challenge.lean              # Exact upstream statements (pure Mathlib, 2 sorry placeholders)
├── Solution.lean               # Complete 0-sorry proof of both target theorems (728 lines)
├── comparator.json             # Theorem list for automated comparator verification
├── formalization.yaml          # Structured metadata (v0.4)
├── lakefile.toml               # Lean 4 Lake project configuration
├── lake-manifest.json          # Pinned Mathlib rev fc4f59e577feb1a4956671bc04ac18aaaf8cd842
├── lean-toolchain              # leanprover/lean4:v4.36.0
├── LICENSE                     # Apache-2.0
└── .github/workflows/palomar-preflight.yml
```

## 6. Key Lemmas & Proof Architecture

- `Erdos256.one_le_f`: Lower bound $1 \le f(n)$ via constant term $Q(0) = 1$ and Parseval's identity (`sum_sq_norm_coeff_eq_circleAverage`).
- `Erdos256.mul_norm_one_sub_sq_le`: Radial damping inequality $r \|1 - w\|^2 \le \|1 - r w\|^2$ for $\|w\| = 1$.
- `Erdos256.hasSum_log_norm_one_sub`: Real-part Taylor series $-\log\|1 - rw\| = \sum_{m=0}^\infty \frac{r^{m+1}}{m+1}\operatorname{Re}(w^{m+1})$.
- `Erdos256.fejer_sum_ge`: Fejér positivity $\sum_{k=1}^p (p + 1 - k)\operatorname{Re}(u^k) \ge -(p + 1)/2$ for $\|u\| = 1$.
- `Erdos256.fejer_prod_le`: Product bound $\prod_{k=1}^p \|1 - z^k\|^{p+1-k} \le \exp\bigl(\frac{p+1}{2}(1 + \log p)\bigr)$.
- `Erdos256.fejerList`, `fejerList_length`, `fejerList_pairwise_le`, `fejerList_prod_norm`: Explicit monotone exponent sequence construction.
- `Erdos256.f_le_exp_atkinson`: Explicit bound $f(n) \le \exp(6\sqrt{n}\log n)$ for all $n \ge 6$.
- `Erdos256.erdos_256.variants.atkinson` & `Erdos256.erdos_256.variants.nthRoot_tendsto`: Target theorems.

## 7. Build & Verification Instructions

```bash
lake build Challenge Solution
```

To check axioms for both target theorems:

```bash
lake env lean --stdin <<'EOF'
import Solution
#print axioms Erdos256.erdos_256.variants.atkinson
#print axioms Erdos256.erdos_256.variants.nthRoot_tendsto
EOF
```

## 8. Axiom & Mechanical Verification Summary

- **Toolchain**: `leanprover/lean4:v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Build status**: `lake build Challenge Solution` passes with **0 errors**, **0 warnings**, and **0 `sorry`** in `Solution.lean`.
- **Axioms (`Erdos256.erdos_256.variants.atkinson`)**: `[propext, Classical.choice, Quot.sound]`
- **Axioms (`Erdos256.erdos_256.variants.nthRoot_tendsto`)**: `[propext, Classical.choice, Quot.sound]`
- **Comparator**: `comparator.json` lists both target theorems with `definition_names: []`; `Solution.lean` does not import `Challenge.lean`.

## 9. Limitations & Scope

- This repository proves the Atkinson upper bound and the Erdős–Szekeres $n$-th root limit; it does not formalize the stronger Belov–Konyagin / Odlyzko bounds or the open main conjecture `erdos_256`.
- No independent human line-by-line review of the Lean proof is claimed beyond automated type-checking, axiom auditing, and upstream statement comparison.

## 10. AI Assistance & Authorship Disclosure

**Author & Maintainer**: 洪浩淼 (Hong Haomiao) (`dumbjack`)

**AI Assistance Disclosure**: Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction. Mechanically verified via Lean 4 / Lake compilation, axiom auditing, and upstream statement alignment checks; no independent human review of the mathematical proof is claimed.

## 11. References & License

- F. V. Atkinson, *On a problem of Erdős and Szekeres*, Canadian Mathematical Bulletin **4** (1961), 7–12.
- P. Erdős and G. Szekeres, *On the product $\prod_{k=1}^n (1 - z^{a_k})$*, Académie Serbe des Sciences. Publications de l'Institut Mathématique **13** (1959), 29–34.
- Upstream statement source: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/256.lean).

Licensed under the [Apache License, Version 2.0](LICENSE).
