import Affine.Caps
import Affine.Reps

namespace GirFive

open Finset
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {A B D : Finset (ZMod p)}

omit [Fact p.Prime] in
private theorem joint_mono {A' B' : Finset (ZMod p)}
    (ha : A ⊆ A') (hb : B ⊆ B') : joint A B D ≤ joint A' B' D := by
  apply sum_le_sum
  intro x _
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨ha (mem_filter.mp hy).1, hb (mem_filter.mp hy).2⟩

theorem saturate (hz : 0 ∉ D) (ha : A ⊆ D) (hb : B ⊆ D) (hab : Disjoint A (-B)) :
    ∃ A' B', Full A' B' D ∧ joint A B D ≤ joint A' B' D := by
  let X := D \ (-B)
  let Y := D \ (-X)
  have hAX : A ⊆ X := fun _ hx => mem_sdiff.mpr ⟨ha hx, disjoint_left.mp hab hx⟩
  have hBY : B ⊆ Y := by
    intro y hy
    simp [Y, X, hy, hb hy]
  have hXD : X ⊆ D := sdiff_subset
  have hYD : Y ⊆ D := sdiff_subset
  have hx : Disjoint X (-Y) := by
    apply disjoint_left.mpr
    intro x ht
    simp [Y, ht]
  have hxy : X ∪ -Y = D ∪ -D := by
    ext x
    have h : -x ∈ B → -x ∈ D := fun hh => hb hh
    simp [Y, X]
    tauto
  have he : joint A B D ≤ joint X Y D := joint_mono hAX hBY
  rcases le_total (#X) (#Y) with h|h
  · exact ⟨X, Y, ⟨hz, hXD, hYD, hx, hxy, h⟩, he⟩
  have hyx : Y ∪ -X = D ∪ -D := by
    ext z
    have ht : -z ∈ X ∪ -Y ↔ -z ∈ D ∪ -D := by rw [hxy]
    simp at ht ⊢
    tauto
  have e : joint X Y D = joint Y X D := sum_congr rfl (fun i _ => reps_comm X Y i)
  exact ⟨Y, X, ⟨hz, hYD, hXD, disjoint_sdiff.symm, hyx, h⟩, he.trans_eq e⟩

private theorem card_even (hp : 3 ≤ p) (hz : 0 ∉ D) : Even #(D ∪ -D) := by
  let S := D ∪ -D
  let T := S.filter fun x => x.val < (-x).val
  have symmS (x : ZMod p) : -x ∈ S ↔ x ∈ S := by simp [S, or_comm]
  have distinct {x : ZMod p} (hx : x ∈ S) : x.val ≠ (-x).val := by
    intro h
    have he := ZMod.val_injective p h
    have hn : (2 : ZMod p) ≠ 0 := by
      intro hc
      have hd := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp hc
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    have hx0 : x = 0 := (mul_eq_zero.mp (show 2*x=0 by linear_combination he)).resolve_left hn
    simp [hx0, S, hz] at hx
  have split : S = T ∪ -T := by
    ext x
    rw [show x ∈ T ∪ -T ↔ x ∈ T ∨ x ∈ -T from mem_union, show x ∈ -T ↔ -x ∈ T by simp]
    simp only [T, mem_filter, symmS, neg_neg]
    constructor
    · intro hx
      rcases lt_or_gt_of_ne (distinct hx) with h | h
      · exact .inl ⟨hx, h⟩
      · exact .inr ⟨hx, h⟩
    · exact fun h => h.elim And.left And.left
  have apart : Disjoint T (-T) := by
    apply disjoint_left.mpr
    intro x hx hx'
    have h1 := (mem_filter.mp hx).2
    have h2 : -x ∈ T := by simpa using hx'
    have h3 : (-x).val < x.val := by simpa using (mem_filter.mp h2).2
    exact (not_lt_of_ge h1.le) h3
  refine ⟨#T, ?_⟩
  change #S = _
  rw [split, card_union_of_disjoint apart, card_neg]

theorem Full.parameters (hp : 3 ≤ p) (hf : Full A B D) :
    ∃ l j : ℕ, #A+#B = 2*l ∧ 2*l+2*j = p-1 ∧ #D ≤ 2*l ∧ l ≤ #D := by
  have hu : #(D ∪ -D) = #A + #B := by
    rw [← hf.cover, card_union_of_disjoint hf.apart, card_neg]
  obtain ⟨l, hl⟩ := card_even hp hf.zero
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).even_sub_one (by omega)
  have hle : #(D ∪ -D) ≤ p - 1 := by
    have hz : 0 ∉ D ∪ -D := by simp [hf.zero]
    have hs : D ∪ -D ⊆ univ.erase 0 :=
      fun x hx => mem_erase.mpr ⟨by rintro rfl; contradiction, mem_univ x⟩
    have ht := card_le_card hs
    rwa [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at ht
  have h₁ : #D ≤ #(D ∪ -D) := card_le_card subset_union_left
  have h₂ := card_le_card hf.right
  have h₃ := hf.order
  exact ⟨l, k-l, by omega, by omega, by omega, by omega⟩

end GirFive
