import Affine.Caps
import Affine.Reps

namespace GirFive
open Finset
open scoped Pointwise

namespace SymmetricProof
variable {p : ℕ} [Fact p.Prime]

private theorem negmem (S : Finset (ZMod p)) (x : ZMod p) : x ∈ -S ↔ -x ∈ S := by
  simp

private def gap (B : Finset (ZMod p)) (x : ZMod p) : ℕ := reps B (-Bᶜ) x

private theorem gap_zero (B : Finset (ZMod p)) : gap B 0 = 0 := by
  simp [gap, reps]

private theorem gap_partition (B : Finset (ZMod p)) (x : ZMod p) :
    gap B x + reps B (-B) x = #B := by
  unfold gap reps
  have h : (B.filter (fun y => x-y ∈ -Bᶜ)) = B.filter (fun y => ¬ x-y ∈ -B) := by
    ext y
    simp
  rw [h]
  have hp := card_filter_add_card_filter_not (s := B) (fun y => x-y ∈ -B)
  omega

private theorem diff_symm (B : Finset (ZMod p)) (x : ZMod p) :
    reps B (-B) x = reps B (-B) (-x) := by
  unfold reps
  apply card_bij (fun y _ => y-x)
  · intro y hy
    simp only [mem_filter, negmem] at hy ⊢
    constructor
    · convert hy.2 using 1; ring
    · convert hy.1 using 1; ring
  · intro y hy z hz h
    exact sub_left_injective h
  · intro y hy
    simp only [mem_filter, negmem] at hy
    refine ⟨y+x, ?_, by simp⟩
    simp only [mem_filter, negmem]
    constructor
    · convert hy.2 using 1; ring
    · convert hy.1 using 1; ring

private theorem gap_symm (B : Finset (ZMod p)) (x : ZMod p) : gap B (-x) = gap B x := by
  have h := gap_partition B x
  have h' := gap_partition B (-x)
  rw [← diff_symm B x] at h'
  omega

private theorem truncated_bound (f : ZMod p → ℕ) (hf : f 0 = 0)
    (S : Finset (ZMod p)) (hz : 0 ∉ S) (t : ℕ) :
    (∑ x : ZMod p, min t (f x)) ≤ (∑ x ∈ S, f x) + (p-1-#S)*t := by
  have hc : #(Sᶜ.erase 0) = p-1-#S := by
    rw [card_erase_of_mem (by simpa using hz), card_compl, ZMod.card]
    omega
  have hp := sum_compl_add_sum S (fun x => min t (f x))
  have he := sum_erase_add Sᶜ (fun x => min t (f x)) (by simpa using hz)
  have h₁ : (∑ x ∈ S, min t (f x)) ≤ ∑ x ∈ S, f x :=
    sum_le_sum (fun _ _ => min_le_right _ _)
  have h₂ : (∑ x ∈ Sᶜ.erase 0, min t (f x)) ≤ #(Sᶜ.erase 0)*t := by
    calc
      _ ≤ ∑ _x ∈ Sᶜ.erase 0, t := sum_le_sum (fun _ _ => min_le_left _ _)
      _ = _ := by simp
  rw [hc] at h₂
  simp only [hf, _root_.min_zero, add_zero] at he
  omega

private theorem gap_bound (pol : PollardAt p) (B S : Finset (ZMod p))
    (l u : ℕ) (hl : l ≤ #B) (hu : u ≤ p-1-#B) (hs : #S=2*u) (hz : 0 ∉ S) :
    gcap l u ≤ ∑ x ∈ S, gap B x := by
  let t := min l u
  have hb : #B ≤ p := by simpa [ZMod.card] using card_le_univ B
  have hc : #(-Bᶜ) = p-#B := by rw [card_neg, card_compl, ZMod.card]
  have ht₁ : t ≤ #B := le_trans (min_le_left _ _) hl
  have ht₂ : t ≤ #(-Bᶜ) := by dsimp [t]; omega
  have hp := pol B (-Bᶜ) t ht₁ ht₂
  have hsum : #B + #(-Bᶜ) = p := by omega
  rw [hsum, min_eq_right (Nat.sub_le p t)] at hp
  have hub := truncated_bound (gap B) (gap_zero B) S hz t
  change t * (p-t) ≤ ∑ x : ZMod p, min t (gap B x) at hp
  rw [hs] at hub
  have hcard : 2*u ≤ p-1 := by
    rw [← hs]
    calc
      #S ≤ #(univ.erase (0 : ZMod p)) := card_le_card (by
        intro y hy
        simp only [mem_erase, mem_univ, and_true]
        intro he
        exact hz (he ▸ hy))
      _ = p-1 := by simp [ZMod.card]
  have ht : t ≤ u := min_le_right _ _
  have hp₂ : 2 ≤ p := (Fact.out : p.Prime).two_le
  have heq : p-t = (p-1-2*u) + (2*u+1-t) := by omega
  change t * (2*u+1-t) ≤ _
  rw [heq] at hp
  nlinarith

private def missing (D : Finset (ZMod p)) : Finset (ZMod p) := Dᶜ.erase 0

private theorem missing_zero (D : Finset (ZMod p)) : 0 ∉ missing D := by simp [missing]

private theorem missing_card (D : Finset (ZMod p)) (hz : 0 ∉ D) :
    #(missing D) = p-1-#D := by
  unfold missing
  rw [card_erase_of_mem (by simpa using hz), card_compl, ZMod.card]
  omega

private theorem missing_double (D : Finset (ZMod p)) :
    missing D ∩ -(missing D) = missing (D ∪ -D) := by
  ext x
  simp [missing, and_assoc, and_comm]

private theorem zero_reps {A B D : Finset (ZMod p)} (hf : Full A B D) :
    reps A B 0 = 0 := by
  unfold reps
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  rcases mem_filter.mp hy with ⟨ha,hb⟩
  exact disjoint_left.mp hf.apart ha (by simpa using hb)

private theorem outside_total {A B D : Finset (ZMod p)} (hf : Full A B D) :
    (∑ x ∈ missing D, reps A B x) + joint A B D = #A * #B := by
  have hp := sum_compl_add_sum D (reps A B)
  have he := sum_erase_add Dᶜ (reps A B) (by simpa using hf.zero)
  rw [zero_reps hf, add_zero] at he
  rw [← he, reps_total] at hp
  exact hp

private theorem gap_le_outside {A B D : Finset (ZMod p)} (hf : Full A B D)
    {x : ZMod p} (hx : x ∈ missing D) :
    gap B x ≤ reps A B x + #(missing D ∩ -(missing D)) := by
  have hxD : x ∉ D := (mem_compl.mp (mem_erase.mp hx).2)
  let W := missing D ∩ -(missing D)
  have hsub : (B.filter (fun y => x-y ∈ -Bᶜ)) ⊆
      (B.filter (fun y => x-y ∈ A)) ∪ W.image (fun z => x-z) := by
    intro y hy
    rcases mem_filter.mp hy with ⟨hyB,hyC⟩
    by_cases ha : x-y ∈ A
    · exact mem_union_left _ (mem_filter.mpr ⟨hyB,ha⟩)
    · apply mem_union_right
      apply mem_image.mpr
      have hnB : x-y ∉ -B := by simpa using hyC
      have hnU : x-y ∉ D ∪ -D := by
        rw [← hf.cover]
        simp only [mem_union, not_or]
        exact ⟨ha,hnB⟩
      have hnD : x-y ∉ D := fun h => hnU (mem_union_left _ h)
      have hnnD : -(x-y) ∉ D := by
        have h : x-y ∉ -D := fun h => hnU (mem_union_right _ h)
        simpa using h
      have hn0 : x-y ≠ 0 := by
        intro he
        have hxy : x=y := sub_eq_zero.mp he
        exact hxD (hxy ▸ hf.right hyB)
      refine ⟨x-y, ?_, by simp⟩
      apply mem_inter.mpr
      constructor
      · simp [missing,hn0,hnD]
      · rw [negmem]
        change -(x-y) ∈ Dᶜ.erase 0
        exact mem_erase.mpr ⟨neg_ne_zero.mpr hn0, mem_compl.mpr hnnD⟩
  have hc := card_le_card hsub
  have hu := card_union_le (B.filter (fun y => x-y ∈ A)) (W.image (fun z => x-z))
  have hi := card_image_le (s := W) (f := fun z => x-z)
  change gap B x ≤ reps A B x + #W
  rw [reps_comm A B x]
  change #(B.filter (fun y => x-y ∈ -Bᶜ)) ≤ #(B.filter (fun y => x-y ∈ A)) + #W
  omega

private theorem neg_gap_sum (B H : Finset (ZMod p)) :
    (∑ x ∈ -H, gap B x) = ∑ x ∈ H, gap B x := by
  apply sum_bij (fun x _ => -x)
  · intro x hx
    simpa using hx
  · intro x hx y hy h
    exact neg_injective h
  · intro y hy
    exact ⟨-y, by simpa using hy, by simp⟩
  · intro x hx
    exact (gap_symm B x).symm

private theorem symmetric_sum (B H : Finset (ZMod p)) :
    (∑ x ∈ H ∪ -H, gap B x) + (∑ x ∈ H ∩ -H, gap B x) =
      2 * ∑ x ∈ H, gap B x := by
  rw [sum_union_inter, neg_gap_sum]
  omega

end SymmetricProof

variable {p : ℕ} [Fact p.Prime] {A B D : Finset (ZMod p)}

open SymmetricProof in
theorem symmetric_cap (hp : 3 ≤ p) (pol : PollardAt p) (hf : Full A B D)
    (l j : ℕ) (hl : #A + #B = 2*l) (hj : 2*l+2*j=p-1) :
    joint A B D + ((gcap l (p-1-#D-j) + gcap l j)/2 - (p-1-#D)*(2*j)) ≤ #A * #B := by
  let H := missing D
  let W := H ∩ -H
  let S := H ∪ -H
  have hH0 : 0 ∉ H := missing_zero D
  have hHcard : #H = p-1-#D := missing_card D hf.zero
  have hA0 : 0 ∉ A := fun h => hf.zero (hf.left h)
  have hB0 : 0 ∉ B := fun h => hf.zero (hf.right h)
  have hU0 : 0 ∉ A ∪ -B := by simp [hA0,hB0]
  have hW : W = missing (A ∪ -B) := by
    dsimp [W,H]
    rw [missing_double, hf.cover]
  have hWcard : #W = 2*j := by
    rw [hW, missing_card _ hU0, card_union_of_disjoint hf.apart, card_neg, hl]
    omega
  have hWle : #W ≤ #H := card_le_card inter_subset_left
  have hjH : j ≤ #H := by omega
  have hScard : #S = 2*(#H-j) := by
    have h := card_union_add_card_inter H (-H)
    change #S + #W = #H + #(-H) at h
    rw [card_neg, hWcard] at h
    omega
  have hS0 : 0 ∉ S := by simpa [S] using hH0
  have hW0 : 0 ∉ W := fun h => hH0 (mem_inter.mp h).1
  have hlB : l ≤ #B := by have h := hf.order; omega
  have hbD : #B ≤ #D := card_le_card hf.right
  have hhB : #H ≤ p-1-#B := by omega
  have h₁ := gap_bound pol B S l (#H-j) hlB (by omega) hScard hS0
  have h₂ := gap_bound pol B W l j hlB (by omega) hWcard hW0
  have hs := symmetric_sum B H
  change (∑ x ∈ S, gap B x) + (∑ x ∈ W, gap B x) = 2*∑ x ∈ H, gap B x at hs
  have hhalf : (gcap l (#H-j) + gcap l j)/2 ≤ ∑ x ∈ H, gap B x := by omega
  have hg : (∑ x ∈ H, gap B x) ≤ (∑ x ∈ H, reps A B x) + #H*(2*j) := by
    calc
      _ ≤ ∑ x ∈ H, (reps A B x + #W) :=
        sum_le_sum (fun x hx => gap_le_outside hf hx)
      _ = _ := by rw [sum_add_distrib]; simp [hWcard]
  have hout := outside_total hf
  change (∑ x ∈ H, reps A B x) + joint A B D = #A * #B at hout
  rw [← hHcard]
  omega

end GirFive
