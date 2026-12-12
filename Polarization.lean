import Density
open MvPolynomial
noncomputable section
namespace MeromorphicBorel

abbrev Multi (r : ℕ) := Fin (r+1) →₀ ℕ
abbrev Form (r D : ℕ) :=
  MultilinearMap (RingHom.id ℂ) (fun _ : Fin D => Fin (r+1) → ℂ) ℂ

variable {r D : ℕ}

theorem index_exists (m : Multi r) (h : Finsupp.degree m = D) :
    ∃ j : Fin D → Fin (r+1), ∀ y : Fin (r+1) → ℂ,
      (∏ i, y (j i)) = m.prod (fun i n => y i ^ n) := by
  let e : Fin D ≃ (Σ i, Fin (m i)) := Fintype.equivOfCardEq (by
    simp [Fintype.card_sigma, ← h, Finsupp.degree_eq_sum])
  refine ⟨fun i => (e i).1, fun y => ?_⟩
  rw [e.prod_comp (fun a => y a.1), Fintype.prod_sigma,
    Finsupp.prod_fintype _ _ (by simp)]
  simp

def polar (j : Fin D → Fin (r+1)) : Form r D :=
  (D.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin D),
    MultilinearMap.domDomCongr σ
      ((MultilinearMap.mkPiAlgebra ℂ (Fin D) ℂ).compLinearMap
        (fun i => LinearMap.proj (R := ℂ) (φ := fun _ : Fin (r+1) => ℂ) (j i)))

theorem polar_apply (j : Fin D → Fin (r+1)) (u : Fin D → Fin (r+1) → ℂ) :
    (D.factorial : ℂ) * polar j u =
      ∑ σ : Equiv.Perm (Fin D), ∏ i, u (σ i) (j i) := by
  simp only [polar, smul_apply, smul_eq_mul, sum_apply,
    mul_inv_cancel_left₀ (show (D.factorial : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  rfl

theorem polar_diag (j : Fin D → Fin (r+1)) (y : Fin (r+1) → ℂ) :
    polar j (fun _ => y) = ∏ i, y (j i) := by
  apply mul_left_cancel₀ (show (D.factorial : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [polar_apply]
  simp [Fintype.card_perm]

/-- Select the z-leading coefficient among terms of the highest jet degree. -/
theorem top_form (s : Finset (Multi r)) (hs : s.Nonempty)
    (hd : ∀ m ∈ s, Finsupp.degree m = D)
    (c : Multi r → Polynomial ℂ) (hc : ∀ m ∈ s, c m ≠ 0) :
    ∃ (p : ℕ) (j : Multi r → Fin D → Fin (r+1)),
      (∀ m ∈ s, (c m).natDegree ≤ p ∧ ∀ y : Fin (r+1) → ℂ,
        (∏ i, y (j m i)) = m.prod (fun i n => y i ^ n)) ∧
      (∑ m ∈ s, (c m).coeff p • polar (j m)) ≠ 0 := by
  classical
  obtain ⟨a,ha,hmax⟩ := s.exists_max_image (fun m => (c m).natDegree) hs
  let p := (c a).natDegree
  let j := fun m => if h : m ∈ s then (index_exists m (hd m h)).choose else fun _ => 0
  have hj (m) (hm : m ∈ s) : ∀ y : Fin (r+1) → ℂ,
      (∏ i, y (j m i)) = m.prod (fun i n => y i ^ n) := by
    unfold j
    rw [dite_eq_left hm]
    exact (index_exists m (hd m hm)).choose_spec
  refine ⟨p,j,fun m hm => ⟨hmax m hm,hj m hm⟩, ?_⟩
  intro hz
  let Q := ∑ m ∈ s, monomial m ((c m).coeff p)
  have hQ : Q = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_zero]
    have he := congrArg (fun T : Form r D => T (fun _ => y)) hz
    simp only [sum_apply, smul_apply, smul_eq_mul,
      polar_diag, zero_apply] at he
    unfold Q
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro m hm
    rw [eval_monomial, hj m hm]
  have hne : Q.coeff a ≠ 0 := by
    unfold Q
    rw [coeff_sum, Finset.sum_eq_single_of_mem a ha]
    · rw [coeff_monomial, ite_eq_left rfl]
      exact Polynomial.leadingCoeff_ne_zero.mpr (hc a ha)
    · intro m _ h
      simp [coeff_monomial, h]
  exact hne (by simp [hQ])
end MeromorphicBorel
