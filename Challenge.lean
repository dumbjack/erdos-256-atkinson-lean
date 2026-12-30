/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

open Polynomial Metric Filter Real

open scoped Asymptotics

namespace Erdos256

/-- The supremum of $\lvert\prod_i (1 - z^{a_i})\rvert$ on the unit circle. -/
noncomputable def supNorm {n : ℕ} (a : Fin n → ℕ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖∏ i, (1 - z ^ a i)‖) '' sphere (0 : ℂ) 1)

/--
$f(n)$ is the largest constant such that
$\max_{|z|=1} \lvert\prod_i (1 - z^{a_i})\rvert \ge f(n)$
for every integers $1 \le a_1 \le \cdots \le a_n$.
-/
noncomputable def f (n : ℕ) : ℝ :=
  sInf {M | ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ Monotone a ∧ M = supNorm a}

/--
Erdős and Szekeres [ErSz59] proved that $\lim_{n\to\infty} f(n)^{1/n} = 1$.
-/
theorem erdos_256.variants.nthRoot_tendsto :
    Tendsto (fun n : ℕ ↦ f n ^ (1 / (n : ℝ))) atTop (nhds 1) := by
  sorry

/--
Atkinson [At61] proved that $\log f(n) \ll n^{1/2} \log n$.
-/
theorem erdos_256.variants.atkinson :
    (fun n ↦ log (f n)) ≪ (fun n ↦ (n : ℝ) ^ (1 / 2 : ℝ) * log n) := by
  sorry

end Erdos256
