import Certificate
import Growth
open UniversalBorel Polynomial
noncomputable section
namespace MeromorphicBorel

theorem small_cert {t : Target} {a : ℂ} {f : ℂ → ℂ}
    (ha : a ∈ sums t.l t.d) (h : Growth t.δ f) :
    Cert t (fun z => f z * Complex.exp (a*z)) 0 := by
  obtain ⟨hf,C,hC⟩ := h
  have ea : AnalyticAt ℂ (fun z => Complex.exp (a*z)) 0 := by fun_prop
  refine ⟨hf.mul ea,Unit,{()},fun _ => a,fun _ => f,0,0,t.δ+‖a‖,
    fun _ _ => ha,fun _ _ => ⟨C,hC⟩,fun _ _ => analyticAt_const,
    fun _ _ => analyticAt_const,by simp,?_⟩
  intro z hz
  simp only [Pi.zero_apply, zero_div, add_zero, zero_add, Finset.sum_singleton]
  rw [← exterior_shift hf t.pos.le hC hz]
  have hE : ∀ n, ‖iteratedDeriv n (fun z => Complex.exp (a*z)) 0‖ ≤ 1*‖a‖^n :=
    fun n => by rw [exp_jet,norm_pow,one_mul]
  exact (exterior_summable (add_nonneg t.pos.le (norm_nonneg a))
    (product_bound hf ea hC hE) hz).hasSum

structure Disk (l : ℕ → ℂ) (E : ℂ → ℂ) where
  s : Finset ℂ
  rates_mem : ∀ a : s, a.val ∈ rates l
  Q : ℂ → Polynomial ℂ
  nz : ∀ a ∈ s, a ≠ 0 → Q a ≠ 0
  H : ℕ → ℂ → ℂ → ℂ
  b : ℝ
  pos : 0 < b
  bound : ∀ j (a : s), Growth b (H j a)
  pure : ∀ j (a : s), a.val ≠ 0 → ∀ z, H j a z = (jetPoly a (Q a) j).eval z
  expand : ∀ j z, iteratedDeriv j E z = ∑ a : s, H j a z * Complex.exp (a.val*z)

variable {l : ℕ → ℂ} {E : ℂ → ℂ} (A : Disk l E) {n r : ℕ}
    (c : Polynomial ℂ) (j : Fin n → Fin (r+1))

def term (y : Fin n → A.s) (z : ℂ) :=
  (c.eval z * ∏ i, A.H (j i).val (y i) z) * Complex.exp ((∑ i, (y i).val)*z)

theorem expand_product (z : ℂ) :
    c.eval z * (∏ i, iteratedDeriv (j i).val E z) = ∑ y, term A c j y z := by
  simp_rw [A.expand]
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_mul_distrib, term, Finset.sum_mul, Complex.exp_sum, mul_assoc]

theorem term_growth (y : Fin n → A.s) :
    Growth (A.b + n * A.b) (fun z => c.eval z * ∏ i, A.H (j i).val (y i) z) := by
  have h := Growth.prod Finset.univ (fun i => A.H (j i).val (y i))
    (fun i => A.bound _ _)
  rw [Finset.card_univ,Fintype.card_fin] at h
  exact (poly_growth c A.pos).mul h

def polyTerm (Q : ℂ → Polynomial ℂ) (y : Fin n → ℂ) :=
  c * ∏ i, jetPoly (y i) (Q (y i)) (j i).val

theorem pure_term (y : Fin n → A.s) (hy : ∀ i, (y i).val ≠ 0) :
    term A c j y = fun z => (polyTerm c j A.Q (fun i => (y i).val)).eval z *
      Complex.exp ((∑ i, (y i).val)*z) := by
  funext z
  simp only [term,polyTerm,eval_mul,eval_prod]
  congr 2
  exact Finset.prod_congr rfl fun i _ => A.pure _ _ (hy i) z

theorem product_top {I : Type} (s : Finset I) (F : I → Polynomial ℂ) (m : I → ℕ)
    (h : ∀ i, (F i).natDegree ≤ m i) :
    (∏ i ∈ s, F i).natDegree ≤ ∑ i ∈ s, m i ∧
    (∏ i ∈ s, F i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, (F i).coeff (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.prod_insert hi,
      coeff_mul_add_eq_of_natDegree_le (h i) ih.1,ih.2]
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add (h i) ih.1),rfl⟩

end MeromorphicBorel
