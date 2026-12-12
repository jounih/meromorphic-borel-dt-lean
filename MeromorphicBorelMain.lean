import Assembly
import Basis
import Laurent
import Shift
import RayCorridor
import Removable
import Mathlib.Algebra.Polynomial.BigOperators
open Filter Topology Metric Polynomial
noncomputable section
namespace MeromorphicBorel

def factorPoly (w b : ℂ) (d : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (d+1), C (b / (-w)^(d+1) * weight w⁻¹ d i) * X^i

theorem factor_degree (w b : ℂ) (d : ℕ) : (factorPoly w b d).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem factor_coeff {w b : ℂ} (hw : w ≠ 0) (hb : b ≠ 0) (d : ℕ) :
    (factorPoly w b d).coeff d ≠ 0 := by
  rw [factorPoly, finsetSum_coeff, Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr
    (Nat.lt_succ_self _))]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    exact mul_ne_zero (div_ne_zero hb (pow_ne_zero _ (neg_ne_zero.mpr hw)))
      (weight_top (inv_ne_zero hw) d)
  · intro i _ hi
    rw [coeff_C_mul_X_pow]; split <;> grind

theorem borel_pole {w : ℂ} (hw : w ≠ 0) (b z : ℂ) (d : ℕ) :
    borel (fun q => b / (q-w)^(d+1)) z =
      (factorPoly w b d).eval z * Complex.exp (w⁻¹*z) := by
  have e : (fun q : ℂ => b / (q-w)^(d+1)) =
      fun q => b / (-w)^(d+1) * (1 / (1-w⁻¹*q)^(d+1)) := by
    funext q
    rw [mul_one_div, div_div, ← mul_pow, show -w * (1-w⁻¹*q) = q-w by field_simp; ring]
  rw [e, borel_scale, borel_power, factorPoly, eval_finsetSum]
  · simp only [eval_mul, eval_C, eval_pow, eval_X, ← mul_assoc, Finset.mul_sum]
  · fun_prop (disch := simp)

def polePoly (w : ℂ) (k : ℕ) (c : ℕ → ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range k, factorPoly w (c i) (k-i-1)

theorem polePoly_top {w : ℂ} {k : ℕ} {c : ℕ → ℂ} (hw : w ≠ 0) (hk : 0 < k)
    (hc : c 0 ≠ 0) :
    (polePoly w k c).natDegree = k-1 ∧ (polePoly w k c).coeff (k-1) ≠ 0 := by
  have h : (polePoly w k c).coeff (k-1) ≠ 0 := by
    rw [polePoly, finsetSum_coeff, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hk)]
    · exact factor_coeff hw hc _
    · intro i hiK hi
      have := Finset.mem_range.mp hiK
      exact coeff_eq_zero_of_natDegree_lt ((factor_degree _ _ _).trans_lt (by omega))
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ h, h⟩
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (factor_degree _ _ _).trans (by omega)

theorem borel_part {w : ℂ} (hw : w ≠ 0) (k : ℕ) (c : ℕ → ℂ) (z : ℂ) :
    borel (part w k c) z = (polePoly w k c).eval z * Complex.exp (w⁻¹*z) := by
  unfold part polePoly
  rw [borel_sum, eval_finsetSum, Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro i hi
    have he : k-i-1+1 = k-i := by have := Finset.mem_range.mp hi; omega
    simpa only [he] using borel_pole hw (c i) z (k-i-1)
  · intro i _
    fun_prop (disch := simp [hw])

theorem borel_decomposition {f : ℂ → ℂ} (hm : MeromorphicOn f Set.univ)
    (h₀ : AnalyticAt ℂ f 0) {R : ℝ} (hr : 0 < R) :
    ∃ (s : Finset ℂ) (Q : ℂ → Polynomial ℂ) (E : ℂ → ℂ) (B : ℝ),
      (s : Set ℂ) = closedBall 0 R ∩ poles f ∧ (∀ w ∈ s, Q w ≠ 0) ∧
      AnalyticOnNhd ℂ E Set.univ ∧ (∀ n, ‖iteratedDeriv n E 0‖ ≤ B*(R⁻¹)^n) ∧
      ∀ z, borel f z = E z + ∑ w ∈ s, (Q w).eval z * Complex.exp (w⁻¹*z) := by
  obtain ⟨s,k,c,H,hs,hk,ha,he⟩ := disk_subtraction hm h₀ R
  obtain ⟨B,hB⟩ := borel_disk_bound hr ha
  have hn (w) (hw : w ∈ s) : w ≠ 0 := by
    intro e
    subst w
    exact pole_not_analytic ((Set.ext_iff.mp hs 0).mp hw).2 h₀
  have hH := ha 0 (mem_closedBall_self hr.le)
  refine ⟨s, fun w => polePoly w (k w) (c w), borel H, B, hs, ?_, borel_entire hH, hB, ?_⟩
  · intro w hw eq
    apply (polePoly_top (hn w hw) (hk w hw).1 (hk w hw).2).2
    change polePoly w (k w) (c w) = 0 at eq
    rw [eq, coeff_zero]
  intro z
  let P := fun w => part w (k w) (c w)
  have hp : ∀ w ∈ s, AnalyticAt ℂ (P w) 0 := fun w hw =>
    part_analytic (hn w hw).symm _ _
  have hP := Finset.analyticAt_fun_sum s hp
  have ht := (borel_hasSum hH z).add (borel_hasSum hP z)
  have hsum : borel (fun q => ∑ w ∈ s, P w q) z =
      ∑ w ∈ s, (polePoly w (k w) (c w)).eval z * Complex.exp (w⁻¹*z) :=
    (borel_sum z hp).trans (Finset.sum_congr rfl fun w hw => borel_part (hn w hw) _ _ _)
  rw [← hsum]
  refine Eq.trans (tsum_congr ?_) ht.tsum_eq
  intro n
  have hfg : f =ᶠ[𝓝 0] H + (fun q => ∑ w ∈ s, P w q) := he
  simp only [taylorCoeff, hfg.iteratedDeriv_eq, iteratedDeriv_add hH.contDiffAt hP.contDiffAt,
    add_div, add_mul]
open UniversalBorel

theorem borel_disk {f : ℂ → ℂ} (hm : MeromorphicOn f Set.univ)
    (h₀ : AnalyticAt ℂ f 0) {w : ℕ → ℂ} (hw : Set.range w = poles f)
    {R : ℝ} (hr : 0 < R) :
    ∃ A : Disk (fun i => (w i)⁻¹) (borel f), A.b = R⁻¹ ∧
      ∀ a, a⁻¹ ∈ closedBall (0 : ℂ) R ∩ poles f → a ∈ A.s := by
  classical
  obtain ⟨s,Q,H,B,hs,hQ,hH,hB,he⟩ := borel_decomposition hm h₀ hr
  have hn (a) (ha : a ∈ s) : a ≠ 0 := by
    rintro rfl
    exact pole_not_analytic ((Set.ext_iff.mp hs 0).mp ha).2 h₀
  let u := s.image (fun a => a⁻¹)
  have hu : 0 ∉ u := by
    rintro h
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp h
    exact inv_ne_zero (hn a ha) e
  let J := fun (j : ℕ) (a z : ℂ) => if a = 0 then iteratedDeriv j H z
    else (jetPoly a (Q a⁻¹) j).eval z
  refine ⟨⟨insert 0 u,?_,fun a => Q a⁻¹,?_,J,R⁻¹,inv_pos.mpr hr,?_,?_,?_⟩,rfl,?_⟩
  · rintro ⟨a,ha⟩
    rcases Finset.mem_insert.mp ha with e | h
    · exact Or.inl e
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    have hp := ((Set.ext_iff.mp hs b).mp hb).2
    rw [← hw] at hp
    obtain ⟨i,rfl⟩ := hp
    exact Or.inr ⟨i,rfl⟩
  · intro a ha ne
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp ha).resolve_left ne)
    simpa using hQ b hb
  · intro j a
    by_cases h : a.val = 0
    · have g : Growth R⁻¹ H := ⟨hH 0 trivial,B,hB⟩
      simpa [J,h] using g.jet j
    · simpa [J,h] using poly_growth (jetPoly a (Q a.val⁻¹) j) (inv_pos.mpr hr)
  · intro j a ne z
    exact ite_eq_right ne
  · intro j z
    let F := fun (a z : ℂ) => (Q a).eval z * Complex.exp (a⁻¹*z)
    have an (a) : ContDiffAt ℂ j (F a) z := by
      unfold F
      simp_rw [eval_eq_sum_range]
      fun_prop
    have e : borel f = H + (fun z => ∑ a ∈ s, F a z) := funext he
    rw [e, iteratedDeriv_add (hH z trivial).contDiffAt
      (ContDiffAt.sum (s := s) (f := F) (fun a _ => an a)),
      iteratedDeriv_fun_sum (fun a _ => an a)]
    refine Eq.trans ?_ (Finset.sum_finset_coe (fun a => J j a z * Complex.exp (a*z))
      (insert 0 u)).symm
    rw [Finset.sum_insert hu]
    simp only [J,ite_eq_left rfl,zero_mul,Complex.exp_zero,mul_one]
    congr 1
    unfold u
    rw [Finset.sum_image (fun _ _ _ _ e => inv_injective e)]
    apply Finset.sum_congr rfl
    intro a ha
    unfold F
    rw [jet_exp_poly,ite_eq_right (inv_ne_zero (hn a ha)),inv_inv]
  · intro a ha
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨a⁻¹,(Set.ext_iff.mp hs _).mpr ha,inv_inv _⟩)

theorem meromorphic_inf_poles_borel_noADE
    {f : ℂ → ℂ} (hm : MeromorphicOn f Set.univ)
    (h₀ : AnalyticAt ℂ f 0) (hi : (poles f).Infinite) : NoADE (borel f) := by
  obtain ⟨w,hw,inj,hn,hl⟩ := enumerate_poles hm h₀ hi
  apply disk_noADE hl (fun _ _ h => inj (inv_injective h)) hn
  intro d x hx δ hδ
  let L := 1 + (↑(d+1 : ℕ) : ℝ)
  let R := L / δ + ∑ i, ‖(x i)⁻¹‖
  have hL : 0 < L := by unfold L; positivity
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨A,hA,ha⟩ := borel_disk hm h₀ hw hr
  refine ⟨A,fun i => ha _ ⟨?_,?_⟩,?_⟩
  · rw [mem_closedBall,dist_zero_right]
    exact (Finset.single_le_sum (f := fun k => ‖(x k)⁻¹‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (by positivity))
  · obtain ⟨k,hk⟩ := hx.1 i
    rw [← hw,← hk,inv_inv]
    exact Set.mem_range_self _
  · rw [hA,← one_add_mul,← div_eq_mul_inv,div_le_iff₀ hr,mul_comm]
    exact (div_le_iff₀ hδ).mp (le_add_of_nonneg_right (by positivity))

end MeromorphicBorel
