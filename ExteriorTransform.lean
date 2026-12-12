import Definitions
open Filter Topology Metric FormalMultilinearSeries
noncomputable section
namespace MeromorphicBorel

def extGerm (h : ℂ → ℂ) (s : ℂ) := ∑' n, iteratedDeriv n h 0 / s^(n+1)

theorem exp_jet (a : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => Complex.exp (a*z)) 0 = a^n := by
  suffices iteratedDeriv n (fun z : ℂ => Complex.exp (a*z)) =
      fun z => a^n * Complex.exp (a*z) by simp [this]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    refine Eq.trans ((((hasDerivAt_id' z).const_mul a).cexp).const_mul (a^n)).deriv ?_
    ring

theorem monomial_jet (a : ℂ) (j n : ℕ) :
    iteratedDeriv n (fun z : ℂ => z^j * Complex.exp (a*z)) 0 =
      (n.choose j : ℂ) * j.factorial * a^(n-j) := by
  change iteratedDeriv n ((fun z : ℂ => z^j) * fun z => Complex.exp (a*z)) 0 = _
  rw [iteratedDeriv_mul (by fun_prop) (by fun_prop), Finset.sum_eq_single j]
  · rw [iteratedDeriv_fun_pow_zero, ite_eq_left rfl, exp_jet]
  · intro i _ hi
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right hi, Nat.cast_zero, mul_zero, zero_mul]
  · intro hj
    simp only [Finset.mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt (show n < j by omega)]

theorem exterior_monomial_hasSum (j : ℕ) {a s : ℂ} (hs : ‖a‖ < ‖s‖) :
    HasSum (fun n => iteratedDeriv n (fun z : ℂ => z^j * Complex.exp (a*z)) 0 / s^(n+1))
      ((j.factorial : ℂ) / (s-a)^(j+1)) := by
  simp_rw [monomial_jet]
  have hp := (norm_nonneg a).trans_lt hs
  have hn := norm_pos_iff.mp hp
  have hr : ‖a/s‖ < 1 := by rw [norm_div]; exact (div_lt_one hp).mpr hs
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one j hr).mul_left
    ((j.factorial : ℂ) / s^(j+1))
  rw [show 1 - a/s = (s-a)/s by rw [sub_div, div_self hn], div_pow (s-a)] at h
  have he : (j.factorial : ℂ) / s^(j+1) * (1 / ((s-a)^(j+1) / s^(j+1))) =
      j.factorial / (s-a)^(j+1) := by
    rw [one_div, inv_div]
    field_simp
  rw [he] at h
  let u := fun n : ℕ => (n.choose j : ℂ) * j.factorial * a^(n-j) / s^(n+1)
  have hz : ∑ i ∈ Finset.range j, u i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [u, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
  have heq : HasSum (fun n => u (n+j)) ((j.factorial : ℂ) / (s-a)^(j+1)) := by
    convert h using 1
    funext n
    simp only [u, Nat.add_sub_cancel, div_pow, pow_add]
    ring
  simpa only [hz, add_zero] using (hasSum_nat_add_iff j).mp heq

theorem exterior_monomial (j : ℕ) {a s : ℂ} (hs : ‖a‖ < ‖s‖) :
    extGerm (fun z => z^j * Complex.exp (a*z)) s = j.factorial / (s-a)^(j+1) :=
  (exterior_monomial_hasSum j hs).tsum_eq

theorem exterior_analytic {h : ℂ → ℂ} {C b : ℝ} (hb : 0 < b)
    (bound : ∀ n, ‖iteratedDeriv n h 0‖ ≤ C*b^n) :
    AnalyticOnNhd ℂ (extGerm h) {s | b < ‖s‖} := by
  let c := fun n => iteratedDeriv n h 0
  let p := ofScalars ℂ c
  let r : NNReal := ⟨b⁻¹, by positivity⟩
  have hr : (r : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_bound C
    intro n
    rw [ofScalars_norm]
    change ‖iteratedDeriv n h 0‖ * (b⁻¹)^n ≤ C
    rw [inv_pow, ← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr (bound n)
  have e : extGerm h = fun s => p.sum s⁻¹ / s := by
    funext s
    change _ = ofScalarsSum c s⁻¹ / s
    rw [ofScalars_sum_eq, ← tsum_div_const]
    apply tsum_congr
    intro n
    simp [c, inv_pow, pow_succ, div_eq_mul_inv, mul_assoc, mul_comm]
  rw [e]
  intro s hs
  change b < ‖s‖ at hs
  have hn := norm_pos_iff.mp (hb.trans hs)
  have hx : s⁻¹ ∈ eball (0 : ℂ) p.radius := by
    apply lt_of_lt_of_le _ hr
    rw [edist_dist, dist_zero_right, norm_inv, ENNReal.ofReal_lt_coe_iff]
    exact inv_lt_inv₀ (hb.trans hs) hb |>.mpr hs
    positivity
  exact ((FormalMultilinearSeries.analyticOnNhd _ hx).comp
    (analyticAt_id.inv hn)).div analyticAt_id hn

end MeromorphicBorel
