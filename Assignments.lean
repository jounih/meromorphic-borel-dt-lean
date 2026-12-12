import Polarization
import RayCorridor
open UniversalBorel Filter Topology
noncomputable section
namespace MeromorphicBorel
variable {d n : ℕ} {l : ℕ → ℂ} {x : Fin (d+1) → ℂ}

theorem short_sum (hn : n ≤ d) (y : Fin n → ℂ) (hy : ∀ i, y i ∈ rates l) :
    (∑ i, y i) ∈ sums l d := by
  induction d, hn using Nat.le_induction with
  | base => exact ⟨y,hy,rfl⟩
  | succ k _ ih =>
    obtain ⟨u,hu,e⟩ := ih
    refine ⟨Fin.cons 0 u,?_,by simp [Fin.sum_univ_succ,e]⟩
    intro i
    cases i using Fin.cases
    · exact Or.inl rfl
    · simpa using hu _

theorem good_outside (hl : Tendsto l atTop (𝓝 0)) (hx : Good l x) :
    (∑ i, x i) ∉ closure (sums l d) := by
  rw [(sums_compact hl d).isClosed.closure_eq]
  rintro ⟨u,hu,e⟩
  have h : ∀ i, (Fin.cons 0 u : Fin (d+1) → ℂ) i ∈ rates l := by
    intro i
    cases i using Fin.cases
    · exact Or.inl rfl
    · simpa using hu _
  exact (hx.2.2 _ h (by simpa [Fin.sum_univ_succ] using e)).2 0 rfl

theorem assignment_perm (hx : Good l x) (y : Fin (d+1) → ℂ)
    (hy : ∀ i, y i ∈ rates l) (he : ∑ i, y i = ∑ i, x i) :
    ∃ σ : Equiv.Perm (Fin (d+1)), ∀ i, y i = x (σ i) := by
  have hb := (hx.2.2 y hy he).1
  have sur (i) : ∃ j, y j = x i := by
    have h : x i ∈ bag y := by rw [hb]; exact Multiset.mem_sum.mpr ⟨i,Finset.mem_univ _,by simp⟩
    obtain ⟨j,_,hj⟩ := Multiset.mem_sum.mp h
    exact ⟨j,(Multiset.mem_singleton.mp hj).symm⟩
  choose g hg using sur
  have inj : Function.Injective g := fun i j e => hx.2.1 ((hg i).symm.trans
    ((congrArg y e).trans (hg j)))
  let σ := Equiv.ofBijective g ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨σ.symm,fun i => ?_⟩
  exact (congrArg y (σ.apply_symm_apply i)).symm.trans (hg _)

theorem perm_sum {s : Finset ℂ} (hx : Good l x) (hs : ∀ a : s, a.val ∈ rates l)
    (hin : ∀ i, x i ∈ s) (F : (Fin (d+1) → s) → ℂ)
    (zero : ∀ y, (∑ i, (y i).val) ≠ ∑ i, x i → F y = 0) :
    (∑ y, F y) = ∑ σ : Equiv.Perm (Fin (d+1)), F (fun i => ⟨x (σ i),hin _⟩) := by
  classical
  let g := fun (σ : Equiv.Perm (Fin (d+1))) (i : Fin (d+1)) => (⟨x (σ i),hin _⟩ : s)
  have inj : Function.Injective g := by
    intro σ τ e
    exact Equiv.ext fun i => hx.2.1 (congrArg Subtype.val (congrFun e i))
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) (f := F) (by
    intro y _ h
    apply zero
    intro e
    obtain ⟨σ,hσ⟩ := assignment_perm hx (fun i => (y i).val) (fun i => hs _) e
    exact h (Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,funext fun i =>
      Subtype.ext (hσ i).symm⟩))]
  exact Finset.sum_image inj.injOn
end MeromorphicBorel
