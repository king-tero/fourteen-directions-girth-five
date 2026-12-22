import Affine.Reps

namespace GirFive.PollardProof
open Finset
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]

private theorem reps_univ_sum (A B : Finset (ZMod p)) (x : ZMod p) :
    reps A B x = ∑ y : ZMod p, if y ∈ A ∧ x-y ∈ B then 1 else 0 := by
  unfold reps
  rw [sum_boole]
  congr 1
  ext y
  simp

private theorem reps_union (A B C : Finset (ZMod p)) (h : Disjoint A B) (x : ZMod p) :
    reps (A ∪ B) C x = reps A C x + reps B C x := by
  simp only [reps_univ_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have hd := Finset.disjoint_left.mp h
  by_cases ha : y ∈ A <;> by_cases hb : y ∈ B <;> by_cases hc : x-y ∈ C <;> simp_all

private theorem reps_le (A B : Finset (ZMod p)) (x : ZMod p) : reps A B x ≤ #B := by
  rw [reps_comm]
  exact card_filter_le _ _

private def shift (B : Finset (ZMod p)) (z : ZMod p) : Finset (ZMod p) :=
  B.image (fun x => x+z)

private theorem shift_card (B : Finset (ZMod p)) (z : ZMod p) : #(shift B z)=#B := by
  exact card_image_of_injective B (add_left_injective z)

private theorem mem_shift (B : Finset (ZMod p)) (z x : ZMod p) :
    x ∈ shift B z ↔ x-z ∈ B := by
  constructor
  · rintro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    simpa using hy
  · intro hx
    exact mem_image.mpr ⟨x-z,hx,by abel⟩

private theorem reps_shift (A B : Finset (ZMod p)) (z x : ZMod p) :
    reps A (shift B z) x = reps A B (x-z) := by
  simp only [reps, mem_shift]
  congr 1
  ext y
  have h : x-y-z=x-z-y := by abel
  simp [h]

private def clipped (A B : Finset (ZMod p)) (t : ℕ) :=
  ∑ x : ZMod p, min t (reps A B x)

private theorem clipped_comm (A B : Finset (ZMod p)) (t : ℕ) :
    clipped A B t = clipped B A t := by
  simp only [clipped, reps_comm A B]

private theorem clipped_shift (A B : Finset (ZMod p)) (z : ZMod p) (t : ℕ) :
    clipped A (shift B z) t = clipped A B t := by
  simp only [clipped, reps_shift]
  exact (Fintype.sum_equiv (Equiv.addRight z) _ _ (by intro x; simp)).symm

private theorem transform (A B : Finset (ZMod p)) (x : ZMod p) :
    reps A B x = reps (A ∪ B) (A ∩ B) x + reps (A \ B) (B \ A) x := by
  have h₁ : B = (A ∩ B) ∪ (B \ A) := by ext y; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have h₂ : A = (A ∩ B) ∪ (A \ B) := by ext y; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have h₃ : A ∪ B = A ∪ (B \ A) := by ext y; simp only [mem_union, mem_sdiff]; tauto
  have hd₁ : Disjoint (A ∩ B) (B \ A) := by simp only [disjoint_left, mem_inter, mem_sdiff]; tauto
  have hd₂ : Disjoint (A ∩ B) (A \ B) := by simp only [disjoint_left, mem_inter, mem_sdiff]; tauto
  have hd₃ : Disjoint A (B \ A) := by simp only [disjoint_left, mem_sdiff]; tauto
  have hy : reps A (B \ A) x =
      reps (A ∩ B) (B \ A) x + reps (A \ B) (B \ A) x := by
    calc
      reps A (B \ A) x = reps ((A ∩ B) ∪ (A \ B)) (B \ A) x :=
        congrArg (fun S => reps S (B \ A) x) h₂
      _ = _ := reps_union _ _ _ hd₂ x
  have hu : reps (A ∪ B) (A ∩ B) x = reps A (A ∩ B) x + reps (B \ A) (A ∩ B) x := by
    calc
      reps (A ∪ B) (A ∩ B) x = reps (A ∪ (B \ A)) (A ∩ B) x :=
        congrArg (fun S => reps S (A ∩ B) x) h₃
      _ = _ := reps_union _ _ _ hd₃ x
  calc
    reps A B x = reps B A x := reps_comm _ _ _
    _ = reps (A ∩ B) A x + reps (B \ A) A x := by
      calc
        reps B A x = reps ((A ∩ B) ∪ (B \ A)) A x := congrArg (fun S => reps S A x) h₁
        _ = _ := reps_union _ _ _ hd₁ x
    _ = reps A (A ∩ B) x + reps A (B \ A) x := by rw [reps_comm (A ∩ B) A, reps_comm (B \ A) A]
    _ = reps A (A ∩ B) x +
        (reps (A ∩ B) (B \ A) x + reps (A \ B) (B \ A) x) := by
      rw [hy]
    _ = reps (A ∪ B) (A ∩ B) x + reps (A \ B) (B \ A) x := by
      rw [hu, reps_comm (B \ A) (A ∩ B)]
      omega

private theorem card_le_p (A : Finset (ZMod p)) : #A ≤ p := by
  simpa [ZMod.card] using card_le_univ A

private theorem partial_shift (A B : Finset (ZMod p))
    (ha : A.Nonempty) (hb : 1 < #B) (hap : #A < p) :
    ∃ z, 0 < #(A ∩ shift B z) ∧ #(A ∩ shift B z) < #B := by
  by_contra hn
  push Not at hn
  have hall (z : ZMod p) (hi : (A ∩ shift B z).Nonempty) : shift B z ⊆ A := by
    have he : A ∩ shift B z = shift B z :=
      eq_of_subset_of_card_le inter_subset_right (by rw [shift_card]; exact hn z hi.card_pos)
    rw [← he]
    exact inter_subset_left
  obtain ⟨b,hb₀⟩ := card_pos.mp (by omega : 0 < #B)
  have hsub : A + shift B (-b) ⊆ A := by
    intro x hx
    obtain ⟨a,ha₀,c,hc,rfl⟩ := mem_add.mp hx
    have he : a-(a-b)=b := by abel
    have hi : (A ∩ shift B (a-b)).Nonempty :=
      ⟨a,mem_inter.mpr ⟨ha₀,(mem_shift B (a-b) a).mpr (by simpa [he] using hb₀)⟩⟩
    apply hall (a-b) hi
    apply (mem_shift B (a-b) (a+c)).mpr
    have he' : a+c-(a-b)=c-(-b) := by abel
    rw [he']
    exact (mem_shift B (-b) c).mp hc
  have hc := ZMod.cauchy_davenport (Fact.out : p.Prime) ha
    (show (shift B (-b)).Nonempty from card_pos.mp (by rw [shift_card]; omega))
  rw [shift_card] at hc
  have hle := card_le_card hsub
  omega

private theorem clipped_transform (A B : Finset (ZMod p)) (t : ℕ) :
    clipped (A ∪ B) (A ∩ B) t ≤ clipped A B t := by
  apply sum_le_sum
  intro x _
  rw [transform A B x]
  omega

private theorem clipped_transform_lower (A B : Finset (ZMod p)) (t : ℕ)
    (ht : #(A ∩ B) ≤ t) :
    #(A ∪ B) * #(A ∩ B) + clipped (A \ B) (B \ A) (t-#(A ∩ B)) ≤ clipped A B t := by
  rw [← reps_total]
  simp only [clipped, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hr := reps_le (A ∪ B) (A ∩ B) x
  rw [transform A B x]
  omega

private theorem ordered : ∀ (n : ℕ) (A B : Finset (ZMod p)), #B=n → #B≤#A →
    ∀ t, t≤#A → t≤#B → t * min p (#A+#B-t) ≤ clipped A B t := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B hBn hBA t htA htB
    by_cases ht : t=0
    · subst t
      simp [clipped]
    by_cases hb : #B≤1
    · have ht₁ : t=1 := by omega
      have hb₁ : #B=1 := by omega
      have hc : clipped A B 1 = #A := by
        unfold clipped
        have hr (x : ZMod p) : min 1 (reps A B x) = reps A B x :=
          Nat.min_eq_right (by have hh := reps_le A B x; omega)
        simp_rw [hr]
        rw [reps_total, hb₁, mul_one]
      simpa [ht₁,hb₁,Nat.min_eq_right (card_le_p A)] using hc.ge
    by_cases hfull : A=univ
    · subst A
      have hr (x : ZMod p) : reps univ B x = #B := by
        rw [reps_comm]
        simp [reps]
      have hc : clipped univ B t = p*t := by
        simp [clipped,hr,Nat.min_eq_left htB,ZMod.card]
      rw [hc]
      simpa [mul_comm] using Nat.mul_le_mul_left t (min_le_left p (#(univ : Finset (ZMod p))+#B-t))
    have hap : #A<p := by
      have hl := card_le_p A
      have hn : #A ≠ p := by
        intro he
        apply hfull
        apply eq_of_subset_of_card_le (subset_univ A)
        simp [ZMod.card,he]
      omega
    obtain ⟨z,hpos,hlt⟩ := partial_shift A B
      (card_pos.mp (by omega)) (by omega) hap
    let C := shift B z
    let I := A ∩ C
    let U := A ∪ C
    let X := A \ C
    let Y := C \ A
    have hC : #C=#B := shift_card B z
    change 0<#I at hpos
    change #I<#B at hlt
    have hU : #U+#I=#A+#B := by
      have hh := card_union_add_card_inter A C
      change #U+#I=#A+#C at hh
      omega
    have hX : #X+#I=#A := card_sdiff_add_card_inter A C
    have hY : #Y+#I=#B := by
      have hh := card_sdiff_add_card_inter C A
      rw [inter_comm C A] at hh
      change #Y+#I=#C at hh
      omega
    have hUp := card_le_p U
    have hAU : #A≤#U := card_le_card subset_union_left
    have hclip : clipped A C t = clipped A B t := clipped_shift A B z t
    suffices hf : t*min p (#A+#B-t) ≤ clipped A C t by
      exact hf.trans_eq hclip
    by_cases hti : t≤#I
    · have hIU : #I≤#U := by omega
      have hh := ih #I (by omega) U I rfl hIU t (by omega) hti
      have he : #U+#I-t=#A+#B-t := by omega
      rw [he] at hh
      exact hh.trans (clipped_transform A C t)
    · have hti' : #I≤t := by omega
      have htX : t-#I≤#X := by omega
      have htY : t-#I≤#Y := by omega
      have hYX : #Y≤#X := by omega
      have hh := ih #Y (by omega) X Y rfl hYX (t-#I) htX htY
      have hbnd : #A+#B-t≤p := by omega
      have hbnd' : #X+#Y-(t-#I)≤p := by omega
      rw [Nat.min_eq_right hbnd'] at hh
      rw [Nat.min_eq_right hbnd]
      have hs : #I+(t-#I)=t := by omega
      have hu : #I+(t-#I)+(#U-t)=#U := by omega
      have ha : #A+#B-t=#I+(#U-t) := by omega
      have hx : #X+#Y-(t-#I)=#U-t := by omega
      calc
        t*(#A+#B-t) = (#I+(t-#I))*(#I+(#U-t)) := by rw [hs,ha]
        _ = (#I+(t-#I)+(#U-t))*#I+(t-#I)*(#U-t) := by ring
        _ = #U*#I+(t-#I)*(#X+#Y-(t-#I)) := by rw [hu,hx]
        _ ≤ #U*#I+clipped X Y (t-#I) := Nat.add_le_add_left hh _
        _ ≤ clipped A C t := clipped_transform_lower A C t hti'

end GirFive.PollardProof

namespace GirFive
open Finset

theorem pollard (p : ℕ) [Fact p.Prime] : PollardAt p := by
  intro A B t htA htB
  by_cases h : #B≤#A
  · exact PollardProof.ordered #B A B rfl h t htA htB
  · have hh := PollardProof.ordered #A B A rfl (by omega) t htB htA
    rw [PollardProof.clipped_comm B A t] at hh
    simpa [add_comm,PollardProof.clipped] using hh

end GirFive
