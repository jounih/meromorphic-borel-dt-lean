import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Sequences
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.RingDivision

open Filter Topology
namespace UniversalBorel
noncomputable section

def rates (lam : ℕ → ℂ) := insert (0 : ℂ) (Set.range lam)

private theorem stable {lam u : ℕ → ℂ} {a : ℂ}
    (h : Tendsto lam atTop (𝓝 0)) (hu : ∀ n, u n ∈ rates lam)
    (ht : Tendsto u atTop (𝓝 a)) (ha : a ≠ 0) :
    ∀ᶠ n in atTop, u n = a := by
  let f := fun n => if lam n = a then 0 else lam n
  have hf : Tendsto f atTop (𝓝 0) := by
    apply h.congr'
    filter_upwards [h.eventually (isOpen_ne.mem_nhds (Ne.symm ha))] with n hn
    exact (ite_eq_right hn).symm
  have hx : a ∉ insert (0 : ℂ) (Set.range f) := by
    rintro (hz | ⟨n, hn⟩)
    · exact ha hz
    · unfold f at hn
      split at hn <;> grind
  filter_upwards [ht.eventually (hf.isCompact_insert_range.isClosed.isOpen_compl.mem_nhds hx)]
    with n hn
  by_contra he
  apply hn
  rcases hu n with hz | ⟨i, hi⟩
  · exact Or.inl hz
  · exact Or.inr ⟨i, by simp [f, hi, he]⟩

def bag {k : ℕ} (x : Fin k → ℂ) : Multiset ℂ := ∑ i, {x i}

def Unique {k : ℕ} (lam : ℕ → ℂ) (x : Fin k → ℂ) : Prop :=
  ∀ y : Fin k → ℂ, (∀ i, y i ∈ rates lam) → (∑ i, y i) = ∑ i, x i →
    bag y = bag x ∧ ∀ i, y i ≠ 0

def sums (lam : ℕ → ℂ) (k : ℕ) : Set ℂ :=
  (fun x : Fin k → ℂ => ∑ i, x i) '' {x | ∀ i, x i ∈ rates lam}

theorem unique_rep_inductive {k : ℕ} {lam : ℕ → ℂ}
    (hl : Tendsto lam atTop (𝓝 0)) (hn : ∀ n, lam n ≠ 0)
    (x : Fin k → ℂ) (hx : ∀ i, x i ∈ Set.range lam)
    (hd : Function.Injective x) (hu : Unique lam x) :
    ∀ᶠ n in atTop, Unique lam (Fin.cons (lam n) x) ∧
      Function.Injective (Fin.cons (lam n) x : Fin (k+1) → ℂ) ∧
      (∑ i, x i) + lam n ∈ (closure (sums lam k))ᶜ := by
  have hc := hl.isCompact_insert_range
  have he : ∀ᶠ n in atTop, Unique lam (Fin.cons (lam n) x) := by
    by_contra bad
    obtain ⟨φ, hφ, hb⟩ := extraction_of_frequently_atTop (show ∃ᶠ n in atTop,
      ¬ Unique lam (Fin.cons (lam n) x) from not_eventually.mp bad)
    unfold Unique at hb
    push Not at hb
    choose y hy hs hb' using hb
    have cp : IsCompact {z : Fin (k+1) → ℂ | ∀ i, z i ∈ rates lam} :=
      isCompact_pi_infinite (fun _ => hc)
    obtain ⟨z, _, ψ, hψ, hz⟩ := cp.tendsto_subseq (x := y) hy
    have eq (n) : (∑ i, y (ψ n) i) = lam (φ (ψ n)) + ∑ i, x i := by
      simpa [Fin.sum_univ_succ] using hs (ψ n)
    have lim : (∑ i, z i) = ∑ i, x i := by
      have t := tendsto_finsetSum Finset.univ (fun i _ => tendsto_pi_nhds.mp hz i)
      have t' := (hl.comp (hφ.comp hψ).tendsto_atTop).add
        (tendsto_const_nhds (x := ∑ i, x i))
      rw [zero_add] at t'
      exact tendsto_nhds_unique t (t'.congr (fun n => (eq n).symm))
    have fix (i) (hi : z i ≠ 0) : ∀ᶠ n in atTop, y (ψ n) i = z i :=
      stable hl (fun n => hy (ψ n) i) (tendsto_pi_nhds.mp hz i) hi
    by_cases hzero : ∃ i, z i = 0
    · obtain ⟨i, hi⟩ := hzero
      rw [Fin.sum_univ_succAbove _ i, hi, zero_add] at lim
      have zm := cp.isClosed.mem_of_tendsto hz (Eventually.of_forall fun n => hy (ψ n))
      obtain ⟨bg, nz⟩ := hu (fun j => z (i.succAbove j)) (fun j => zm _) lim
      obtain ⟨n, hf⟩ := (eventually_all.mpr fun j => fix _ (nz j)).exists
      have yi := eq n
      rw [Fin.sum_univ_succAbove _ i] at yi
      simp_rw [hf] at yi
      rw [lim] at yi
      have hyi := add_right_cancel yi
      have be : bag (y (ψ n)) = bag (Fin.cons (lam (φ (ψ n))) x) := by
        unfold bag at *
        rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succ]
        simp only [hf, hyi, Fin.cons_zero, Fin.cons_succ]
        rw [bg]
      obtain ⟨j, hj⟩ := hb' (ψ n) be
      by_cases ji : j = i
      · subst j
        exact hn _ (hyi.symm.trans hj)
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ji
      exact nz a ((hf a).symm.trans hj)
    · push Not at hzero
      obtain ⟨n, hf⟩ := (eventually_all.mpr fun i => fix i (hzero i)).exists
      have e := eq n
      simp_rw [hf, lim] at e
      exact hn _ (add_right_cancel (e.symm.trans (zero_add _).symm))
  have cs : IsCompact (sums lam k) :=
    (isCompact_pi_infinite (fun _ : Fin k => hc)).image
      (continuous_finsetSum _ fun i _ => continuous_apply i)
  have avoid : ∀ᶠ n in atTop, ∀ i, lam n ≠ x i := by
    apply eventually_all.mpr
    intro i
    obtain ⟨j, hj⟩ := hx i
    exact hl.eventually (isOpen_ne.mem_nhds (show 0 ≠ x i by rw [← hj]; exact (hn j).symm))
  filter_upwards [he, avoid] with n un av
  refine ⟨un, ?_, ?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [av, Ne.symm (av _), hd.eq_iff]
  · rw [cs.isClosed.closure_eq]
    rintro ⟨y, hy, e⟩
    have eq : (∑ i, (Fin.cons (0 : ℂ) y : Fin (k+1) → ℂ) i) =
        ∑ i, (Fin.cons (lam n) x : Fin (k+1) → ℂ) i := by
      simp [Fin.sum_univ_succ, e, add_comm]
    have hmem : ∀ i, (Fin.cons (0 : ℂ) y : Fin (k+1) → ℂ) i ∈ rates lam := by
      intro i
      cases i using Fin.cases
      · exact Or.inl rfl
      · exact hy _
    exact (un _ hmem eq).2 0 rfl

open MvPolynomial

def Tail (lam : ℕ → ℂ) : (d : ℕ) → ((Fin d → ℂ) → Prop) → Prop
  | 0, P => P 0
  | d+1, P => ∀ᶠ n in atTop, Tail lam d (fun x => P (Fin.cases (lam n) x))

theorem zariski_dense_tail_poly {d : ℕ} {lam : ℕ → ℂ} (hi : Function.Injective lam)
    (p : MvPolynomial (Fin d) ℂ) (h : Tail lam d (fun x => eval x p = 0)) : p = 0 := by
  induction d with
  | zero =>
    apply MvPolynomial.funext
    intro x
    rw [Subsingleton.elim x 0, map_zero]
    exact h
  | succ d ih =>
    apply (finSuccEquiv ℂ d).injective
    rw [map_zero]
    apply Polynomial.eq_zero_of_infinite_isRoot
    rw [Tail, eventually_atTop] at h
    obtain ⟨N, hN⟩ := h
    have inj : Function.Injective (fun n : ℕ => C (σ := Fin d) (lam (N+n))) :=
      (C_injective ..).comp (hi.comp (add_right_injective N))
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n, rfl⟩
    apply ih
    simp only [eval_polynomial_eval_finSuccEquiv, eval_C]
    exact hN _ (Nat.le_add_right N n)

def v (r : ℕ) (t : ℂ) (j : Fin (r+1)) := t ^ j.val

theorem vandermonde_span_kills_form {d r : ℕ}
    (T : MultilinearMap (RingHom.id ℂ) (fun _ : Fin d => Fin (r+1) → ℂ) ℂ)
    (h : ∀ t : Fin d → ℂ, T (fun i => v r (t i)) = 0) : T = 0 := by
  apply MultilinearMap.ext_of_span_eq_top (g := fun {_} => v r) _ h
  intro i
  let a : Fin (r+1) → ℂ := fun j => j.val
  let M := Matrix.vandermonde a
  have ha : Function.Injective a := by
    intro j k e
    exact Fin.ext (Nat.cast_injective (R := ℂ) e)
  have det : IsUnit M.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr ha)
  apply Submodule.eq_top_iff'.mpr
  intro y
  have e : Matrix.vecMul (Matrix.vecMul y M⁻¹) M = y := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ det, Matrix.vecMul_one]
  rw [← e, Matrix.vecMul_eq_sum]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self (f := v r) (a j)))

theorem odd_prime_collision_witness : (1 : ℚ)/5 + 1/7 = 1/3 + 1/105 := by norm_num

theorem square_lattice_collision_witness (p : ℂ) (hp : p ≠ 0) :
    1 / (p + p * Complex.I) + 1 / (p - p * Complex.I) = 1 / p := by
  have a : (1 : ℂ) + Complex.I ≠ 0 := by intro e; simpa using congrArg Complex.re e
  have b : (1 : ℂ) - Complex.I ≠ 0 := by intro e; simpa using congrArg Complex.re e
  rw [← mul_one_add, ← mul_one_sub]
  field_simp
  linear_combination Complex.I_sq

#print axioms unique_rep_inductive
#print axioms zariski_dense_tail_poly
#print axioms vandermonde_span_kills_form
#print axioms odd_prime_collision_witness
#print axioms square_lattice_collision_witness
end
end UniversalBorel
