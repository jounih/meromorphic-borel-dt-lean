import Jets
open Polynomial
noncomputable section
namespace MeromorphicBorel

def Growth (a : ℝ) (f : ℂ → ℂ) :=
  AnalyticAt ℂ f 0 ∧ ∃ C : ℝ, ∀ n, ‖iteratedDeriv n f 0‖ ≤ C*a^n

variable {a b : ℝ} {f g : ℂ → ℂ}

theorem Growth.mul (h : Growth a f) (k : Growth b g) : Growth (a+b) (f*g) := by
  obtain ⟨hf,A,ha⟩ := h
  obtain ⟨hg,B,hb⟩ := k
  exact ⟨hf.mul hg,A*B,product_bound hf hg ha hb⟩

theorem Growth.mono (h : Growth a f) (ha : 0 ≤ a) (hab : a ≤ b) : Growth b f := by
  obtain ⟨hf,A,hA⟩ := h
  have hn : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 0)
  exact ⟨hf,A,fun n => (hA n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ha hab n) hn)⟩

theorem Growth.prod {I : Type} (s : Finset I) (F : I → ℂ → ℂ)
    (h : ∀ i, Growth a (F i)) :
    Growth (s.card * a) (fun z => ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    refine ⟨analyticAt_const,1,fun n => ?_⟩
    rw [iteratedDeriv_const]
    cases n <;> simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm _ a]
    exact (h i).mul ih

theorem poly_growth (P : Polynomial ℂ) (ha : 0 < a) : Growth a (fun z => P.eval z) := by
  let s := Finset.range (P.natDegree+1)
  let F := fun (i : ℕ) (z : ℂ) => P.coeff i * z^i
  have e : (fun z => P.eval z) = fun z => ∑ i ∈ s, F i z := funext eval_eq_sum_range
  have an (i) : AnalyticAt ℂ (F i) 0 := by unfold F; fun_prop
  rw [e]
  refine ⟨Finset.analyticAt_fun_sum s (fun i _ => an i),
    ∑ i ∈ s, ‖P.coeff i * (i.factorial : ℂ)‖ / a^i,fun n => ?_⟩
  rw [iteratedDeriv_fun_sum (fun i _ => (an i).contDiffAt), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  unfold F
  rw [iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_fun_pow_zero]
  split
  · subst n
    rw [div_mul_cancel₀ _ (by positivity)]
  · rw [Nat.cast_zero,mul_zero,norm_zero]
    positivity

theorem Growth.jet (h : Growth a f) (j : ℕ) : Growth a (iteratedDeriv j f) := by
  obtain ⟨hf,A,hA⟩ := h
  refine ⟨?_,A*a^j,jet_bound hA j⟩
  induction j with
  | zero => simpa using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

end MeromorphicBorel
