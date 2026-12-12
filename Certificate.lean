import Extraction
import Jets
import Shift
open Filter Topology UniversalBorel Polynomial
noncomputable section
namespace MeromorphicBorel

structure Target where
  l : ℕ → ℂ
  d : ℕ
  S : ℂ
  M : ℕ
  δ : ℝ
  pos : 0 < δ

/-- Exterior identity for one summand, with the cleared value recorded in c. -/
def Cert (t : Target) (f : ℂ → ℂ) (c : ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧
  ∃ (ι : Type) (s : Finset ι) (μ : ι → ℂ) (h : ι → ℂ → ℂ) (G P : ℂ → ℂ) (R : ℝ),
    (∀ i ∈ s, μ i ∈ sums t.l t.d) ∧
    (∀ i ∈ s, ∃ C : ℝ, ∀ n, ‖iteratedDeriv n (h i) 0‖ ≤ C*t.δ^n) ∧
    (∀ z, z ∉ sums t.l (t.d+1) ∨ z = t.S → AnalyticAt ℂ G z) ∧
    AnalyticOnNhd ℂ P Set.univ ∧ P t.S = c * t.M.factorial ∧
    ∀ z : ℂ, R < ‖z‖ → HasSum (fun n => iteratedDeriv n f 0 / z^(n+1))
      (P z / (z-t.S)^(t.M+1) + G z + ∑ i ∈ s, extGerm (h i) (z-μ i))

variable {t : Target} {f g : ℂ → ℂ} {c b : ℂ}

theorem Cert.add (hf : Cert t f c) (hg : Cert t g b) : Cert t (f+g) (c+b) := by
  obtain ⟨af,I,s,u,h,G,P,R,a₁,a₂,a₃,a₄,a₅,a₆⟩ := hf
  obtain ⟨ag,J,w,v,k,H,Q,L,b₁,b₂,b₃,b₄,b₅,b₆⟩ := hg
  refine ⟨af.add ag,I ⊕ J,s.disjSum w,Sum.elim u v,Sum.elim h k,G+H,P+Q,max R L,
    ?_,?_,fun z hz => (a₃ z hz).add (b₃ z hz),fun z hz => (a₄ z hz).add (b₄ z hz),
    by simp only [Pi.add_apply,a₅,b₅,add_mul],?_⟩
  · rintro (i|j) hi
    · exact a₁ i (by simpa using hi)
    · exact b₁ j (by simpa using hi)
  · rintro (i|j) hi
    · exact a₂ i (by simpa using hi)
    · exact b₂ j (by simpa using hi)
  intro z hz
  obtain ⟨hr,hl⟩ := max_lt_iff.mp hz
  simp only [iteratedDeriv_add af.contDiffAt ag.contDiffAt, Pi.add_apply, add_div,
    Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]
  convert (a₆ z hr).add (b₆ z hl) using 1
  ring

theorem Cert.sum {I : Type} (s : Finset I) (F : I → ℂ → ℂ) (C : I → ℂ)
    (h : ∀ i ∈ s, Cert t (F i) (C i)) :
    Cert t (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨analyticAt_const,Unit,∅,0,0,0,0,0,by simp,by simp,
      fun _ _ => analyticAt_const,fun _ _ => analyticAt_const,by simp,?_⟩
    intro z _
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem extraction_test {l : ℕ → ℂ} {d : ℕ} {S : ℂ}
    (hl : Tendsto l atTop (𝓝 0)) (hs : S ∉ closure (sums l d)) :
    ∃ δ : ℝ, ∃ hp : 0 < δ, ∀ M f c, Cert ⟨l,d,S,M,δ,hp⟩ f c → (∀ z, f z = 0) → c = 0 := by
  obtain ⟨δ,hp,kill⟩ := extract_leading hl hs
  refine ⟨δ,hp,?_⟩
  rintro M f c ⟨_,I,s,u,h,G,P,R,a,b,g,p,e,w⟩ hf
  have hz := kill I s u h G P M R a b g p (by
    intro z hz
    have y := (w z hz).tsum_eq.symm
    rw [show f = fun _ => 0 from funext hf] at y
    simpa [iteratedDeriv_const] using y)
  change P S = c * (M.factorial : ℂ) at e
  exact (mul_eq_zero.mp (e.symm.trans hz)).resolve_right
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

set_option maxHeartbeats 600000 in
theorem pure_power (a : ℂ) (ha : a ∈ sums t.l (t.d+1)) (j : ℕ)
    (hj : a = t.S → j ≤ t.M) (c : ℂ) :
    Cert t (fun z => c * (z^j * Complex.exp (a*z)))
      (if a = t.S ∧ j = t.M then c else 0) := by
  have an : AnalyticAt ℂ (fun z : ℂ => z^j * Complex.exp (a*z)) 0 := by fun_prop
  have h (z : ℂ) (hz : ‖a‖ < ‖z‖) := (exterior_monomial_hasSum j hz).mul_left c
  by_cases e : a = t.S
  · subst a
    refine ⟨analyticAt_const.mul an,Unit,∅,0,0,0,
      fun z => c * j.factorial * (z-t.S)^(t.M-j),‖t.S‖,by simp,by simp,
      fun _ _ => analyticAt_const,fun _ _ => by fun_prop,?_,?_⟩
    · by_cases hj' : j = t.M
      · simp [hj']
      · simp [hj', zero_pow (show t.M-j ≠ 0 by have := hj rfl; omega)]
    intro z hz
    have hn : z-t.S ≠ 0 := sub_ne_zero.mpr (by intro he; rw [he] at hz; exact lt_irrefl _ hz)
    simp only [iteratedDeriv_const_mul c an.contDiffAt, mul_div_assoc,
      Finset.sum_empty, Pi.zero_apply, add_zero]
    convert h z hz using 1
    rw [show t.M+1 = (t.M-j)+(j+1) by have := hj rfl; omega, pow_add]
    field_simp
  refine ⟨analyticAt_const.mul an,Unit,∅,0,0,
    fun z => c * (j.factorial / (z-a)^(j+1)),0,‖a‖,by simp,by simp,?_,
    fun _ _ => analyticAt_const,by simp [e],?_⟩
  · intro z hz
    have hn : z-a ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact hz.elim (· ha) e)
    fun_prop (disch := exact pow_ne_zero _ hn)
  intro z hz
  simpa only [iteratedDeriv_const_mul c an.contDiffAt, mul_div_assoc,
    Finset.sum_empty, Pi.zero_apply, zero_div, zero_add, add_zero] using h z hz

theorem pure_poly (a : ℂ) (ha : a ∈ sums t.l (t.d+1)) (P : Polynomial ℂ)
    (hp : a = t.S → P.natDegree ≤ t.M) :
    Cert t (fun z => P.eval z * Complex.exp (a*z)) (if a = t.S then P.coeff t.M else 0) := by
  let N := max P.natDegree t.M
  have he (z : ℂ) : P.eval z * Complex.exp (a*z) =
      ∑ j ∈ Finset.range (N+1), P.coeff j * (z^j * Complex.exp (a*z)) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (show P.natDegree ≤ N from le_max_left _ _)),
      Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [he]
  have h := Cert.sum (t := t) (Finset.range (N+1))
    (fun j z => P.coeff j * (z^j * Complex.exp (a*z)))
    (fun j => if a = t.S ∧ j = t.M then P.coeff j else 0)
    (fun j hj => pure_power a ha j (fun e => by
      have := Finset.mem_range.mp hj
      unfold N at this
      have := hp e
      omega) _)
  by_cases e : a = t.S
  · simpa [e, Finset.mem_range, show t.M < N+1 from Nat.lt_succ_of_le (le_max_right _ _)] using h
  · simpa [e] using h

end MeromorphicBorel
