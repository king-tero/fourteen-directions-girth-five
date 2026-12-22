import Affine.Sums

namespace GirFive

open Finset
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

theorem reps_pairs (A B : Finset (ZMod p)) (x : ZMod p) :
    reps A B x = #((A ×ˢ B).filter fun ab => ab.1 + ab.2 = x) := by
  change #(A.filter fun y => x - y ∈ B) = _
  apply card_bij (fun y _ => (y, x - y))
  · intro y hy
    simp only [mem_filter, mem_product] at hy ⊢
    exact ⟨⟨hy.1, hy.2⟩, by abel⟩
  · intro y _ z _ h
    exact congrArg Prod.fst h
  · intro ab hab
    simp only [mem_filter, mem_product] at hab
    have hsub : x - ab.1 = ab.2 := by linear_combination -hab.2
    exact ⟨ab.1, by simp [hab.1.1, hsub, hab.1.2], Prod.ext rfl hsub⟩

theorem reps_total (A B : Finset (ZMod p)) :
    (∑ x : ZMod p, reps A B x) = #A * #B := by
  simp_rw [reps_pairs]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem joint_pairs (A B D : Finset (ZMod p)) :
    joint A B D = #((A ×ˢ B).filter fun ab => ab.1 + ab.2 ∈ D) := by
  unfold joint
  simp_rw [reps_pairs]
  exact sum_card_fiberwise_eq_card_filter _ _ _

theorem reps_comm (A B : Finset (ZMod p)) (x : ZMod p) :
    reps A B x = reps B A x := by
  unfold reps
  apply card_bij (fun y _ => x-y)
  · intro y hy
    simp only [mem_filter] at hy ⊢
    exact ⟨hy.2, by simpa using hy.1⟩
  · intro y hy z hz h
    exact sub_right_injective h
  · intro y hy
    simp only [mem_filter] at hy
    refine ⟨x-y, ?_, by simp⟩
    simp only [mem_filter]
    exact ⟨hy.2, by simpa using hy.1⟩

end GirFive
