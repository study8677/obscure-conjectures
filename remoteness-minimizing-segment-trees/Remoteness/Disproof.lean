/-
  Remoteness/Disproof.lean

  Complete first-principles formal disproof of Conjecture 4.4 of
  Imran Allie, Brandon Du Preez, Zion Hefty, and Sonwabile Mafunda,
  "Proximity and Remoteness in Trees with given Segment Sequence" (arXiv:2611.27685):

    Conjecture (Allie–Du Preez–Hefty–Mafunda):
    Let D = (ℓ₁, ℓ₂, …, ℓ_k) be a segment sequence. Then the D-tree with minimum
    remoteness is starlike or a (Δ, 2)-D-tree.

  We formally refute this conjecture with three explicit (Δ, 3)-D-tree counterexamples
  (exhaustive over all h ≤ 2 D-trees for each fixed segment sequence D):
  1. Smallest order reported (n = 125, k = 13, margin = 2):
       D₁₂₅ = [50, 21, 10, 10, 9, 9, 9, 1, 1, 1, 1, 1, 1]
       max σ(T₁₂₅) = 5268 < 5270 ≤ max σ(G) for every D₁₂₅-tree G with ≤ 2 branch vertices.
  2. Fewest distinct segment lengths reported (4 distinct values, n = 211, k = 10, margin = 1):
       D₂₁₁ = [127, 42, 12, 12, 12, 1, 1, 1, 1, 1]
       max σ(T₂₁₁) = 19373 < 19374 ≤ max σ(G) for every D₂₁₁-tree G with ≤ 2 branch vertices.
  3. Fewest segments reported (k = 8, n = 580, margin = 1):
       D₅₈₀ = [336, 193, 27, 10, 10, 1, 1, 1]
       max σ(T₅₈₀) = 157045 < 157046 ≤ max σ(G) for every D₅₈₀-tree G with ≤ 2 branch vertices.
-/

import Remoteness.ChainTree

namespace Remoteness

/-! ### Part 1: No 0-Branch Trees When `D.length ≥ 2` -/

private theorem walk_closed_mem' {n : Nat} {G : SimpleGraph n} {P : Fin n → Prop}
    (hclosed : ∀ x, P x → ∀ y, G.adj x y = true → P y)
    {u v : Fin n} (w : Walk G u v) (hu : P u) : P v := by
  induction w with
  | nil _ => exact hu
  | @cons p q _ hpq _ ih => exact ih (hclosed p hu q hpq)

/-- A tree with `0` branch vertices (maximum degree `≤ 2`) can have at most `1` segment. -/
theorem zero_branch_seg_length_le_one {n : Nat} {G : SimpleGraph n} {D : List Nat}
    (hT : IsTree G) (hSeq : HasSegmentSequence G D) (hB0 : numBranchVertices G = 0) :
    D.length ≤ 1 := by
  rcases hSeq with ⟨_, segs, hDecomp, hPermD⟩
  have hlt3 : ∀ v : Fin n, deg G v < 3 := by
    intro v
    by_cases h : deg G v < 3
    · exact h
    · exfalso
      have hv_ge : deg G v ≥ 3 := by omega
      have hmem : v ∈ branchVertices G := by
        simp only [branchVertices, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact hv_ge
      have hpos : 0 < numBranchVertices G := List.length_pos_of_mem hmem
      omega
  have hlen_segs : segs.length ≤ 1 := by
    cases h : segs with
    | nil => simp
    | cons s0 rest =>
      cases rest with
      | nil => simp
      | cons s1 rest' =>
        exfalso
        rw [h] at hDecomp
        have hclosed : ∀ x, x ∈ s0.verts → ∀ y, G.adj x y = true → y ∈ s0.verts := by
          intro x hx y hadj
          rcases hDecomp.unique_idx hadj with ⟨k, hk_edge, _⟩
          have hx_k : x ∈ ((s0 :: s1 :: rest').get k).verts := Walk.hasEdge_mem_verts_left _ hk_edge
          have hk0 : k = ⟨0, Nat.zero_lt_succ _⟩ :=
            seg_nonbranch_unique hDecomp hx_k hx (hlt3 x)
          rw [hk0] at hk_edge
          exact Walk.hasEdge_mem_verts_right _ hk_edge
        rcases hT.1 s0.startVert s1.startVert with ⟨w⟩
        have hs1_in_s0 : s1.startVert ∈ s0.verts :=
          walk_closed_mem' hclosed w s0.walk.start_mem_verts
        have h01 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (s0 :: s1 :: rest').length) = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ :=
          seg_nonbranch_unique hDecomp hs1_in_s0 s1.walk.start_mem_verts (hlt3 s1.startVert)
        exact Nat.noConfusion (congrArg Fin.val h01)
  have hlenD : D.length = segs.length := by
    have := hPermD.length_eq
    simpa using this.symm
  omega

/-! ### Part 2: Elementary Multiset Count & Sum Helpers -/

private theorem sum_eq_of_mem_one (A : List Nat) (a : Nat)
    (hmem : ∀ x ∈ A, x = a) : A.sum = a * A.count a := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    have hxa : x = a := hmem x List.mem_cons_self
    subst hxa
    have hxs := ih (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons, List.count_cons, beq_self_eq_true, ↓reduceIte, hxs, Nat.mul_add, Nat.mul_one]
    omega

private theorem sum_eq_of_mem_two (A : List Nat) (a b : Nat) (hne : a ≠ b)
    (hmem : ∀ x ∈ A, x = a ∨ x = b) :
    A.sum = a * A.count a + b * A.count b := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    have hxs := ih (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
    rcases hmem x List.mem_cons_self with rfl | rfl
    · have hba : (x == b) = false := beq_false_of_ne hne
      simp only [List.sum_cons, List.count_cons, beq_self_eq_true, hba, ↓reduceIte,
                 Bool.false_eq_true, hxs, Nat.mul_add, Nat.mul_one]
      omega
    · have hab : (x == a) = false := beq_false_of_ne hne.symm
      simp only [List.sum_cons, List.count_cons, beq_self_eq_true, hab, ↓reduceIte,
                 Bool.false_eq_true, hxs, Nat.mul_add, Nat.mul_one]
      omega

private theorem count_le_of_perm_cons_append {D A B : List Nat} {L : Nat}
    (hPerm : List.Perm D (L :: (A ++ B))) (v : Nat) :
    A.count v + B.count v ≤ D.count v := by
  have hc := hPerm.count_eq (a := v)
  simp only [List.count_cons, List.count_append] at hc
  omega

private theorem count_pos_of_mem {A : List Nat} {x : Nat} (h : x ∈ A) : 1 ≤ A.count x :=
  List.count_pos_iff.mpr h

private theorem mem_of_count_pos {A : List Nat} {x : Nat} (h : 0 < A.count x) : x ∈ A :=
  List.count_pos_iff.mp h

private theorem perm_mem_split {D A B : List Nat} {L x : Nat}
    (hPerm : List.Perm D (L :: (A ++ B))) (hx : x ∈ D) (hne : L ≠ x) :
    x ∈ A ∨ x ∈ B := by
  have hmem := hPerm.mem_iff.mp hx
  rcases List.mem_cons.mp hmem with rfl | hAB
  · exact absurd rfl hne
  · exact List.mem_append.mp hAB

private theorem exists_mem_of_length_ge {A : List Nat} (h : 1 ≤ A.length) :
    ∃ x, x ∈ A := by
  cases A with
  | nil => simp at h
  | cons x _ => exact ⟨x, List.mem_cons_self⟩

private theorem le_sum_of_mem {A : List Nat} {x : Nat} (hx : x ∈ A) : x ≤ A.sum := by
  induction A with
  | nil => cases hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp
    · have := ih hmem; simp; omega

private theorem remotenessLt_of_eq_order {n₁ n₂ : Nat} {G₁ : SimpleGraph n₁} {G₂ : SimpleGraph n₂}
    (hn : n₂ = n₁) (h2 : 2 ≤ n₁) (hlt : maxTransmission G₁ < maxTransmission G₂) :
    RemotenessLt G₁ G₂ := by
  subst hn
  unfold RemotenessLt
  exact Nat.mul_lt_mul_of_pos_right hlt (by omega)

/-! ### Part 3: Headline Counterexample — Smallest Order Reported (`n = 125`, `k = 13`, margin `= 2`) -/

def D125 : List Nat := [50, 21, 10, 10, 9, 9, 9, 1, 1, 1, 1, 1, 1]

def spec125 : ThreeBranchSpec where
  L1 := 50
  L2 := 21
  P0 := [9, 9, 9]
  P1 := [10, 10]
  P2 := [1, 1, 1, 1, 1, 1]
  hL1 := by decide
  hL2 := by decide
  hP0_len := by decide
  hP1_len := by decide
  hP2_len := by decide
  hP0_pos := by intro p hp; simp at hp; omega
  hP1_pos := by intro p hp; simp at hp; omega
  hP2_pos := by intro p hp; simp at hp; omega

abbrev T125 : SimpleGraph 125 := spec125.graph

private theorem perm_spec125_D125 :
    List.Perm (spec125.L1 :: spec125.L2 :: (spec125.P0 ++ spec125.P1 ++ spec125.P2)) D125 := by
  rw [List.perm_iff_count]
  intro x
  by_cases h50 : x = 50; · subst h50; decide
  by_cases h21 : x = 21; · subst h21; decide
  by_cases h10 : x = 10; · subst h10; decide
  by_cases h9 : x = 9; · subst h9; decide
  by_cases h1 : x = 1; · subst h1; decide
  have hc1 : (spec125.L1 :: spec125.L2 :: (spec125.P0 ++ spec125.P1 ++ spec125.P2)).count x = 0 :=
    List.count_eq_zero.mpr (by simp [spec125, h50, h21, h10, h9, h1])
  have hc2 : D125.count x = 0 :=
    List.count_eq_zero.mpr (by simp [D125, h50, h21, h10, h9, h1])
  rw [hc1, hc2]

theorem T125_isTree : IsTree T125 := spec125.graph_isTree

theorem T125_numBranch : numBranchVertices T125 = 3 := spec125.numBranchVertices_eq_three

theorem T125_segSeq : HasSegmentSequence T125 D125 :=
  spec125.hasSegmentSequence D125 (by decide) perm_spec125_D125

theorem T125_maxTransmission : maxTransmission T125 = 5268 := by
  have hC : segConst D125 = 1757 := by decide
  have hS : D125.sum = 124 := by decide
  have hle : maxTransmission T125 ≤ 5268 := by
    apply spec125.maxTransmission_le D125 perm_spec125_D125 5268
    · intro p hp; simp only [spec125, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> (rw [hC, hS]; decide)
    · intro p hp; simp only [spec125, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> (rw [hC, hS]; decide)
    · intro p hp; simp only [spec125, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hC, hS]; decide)
  have hge : 5268 ≤ maxTransmission T125 := by
    have h := spec125.maxTransmission_ge_P0 D125 perm_spec125_D125 (p := 9) (by simp [spec125])
    rw [hC, hS] at h
    exact Nat.le_trans (by decide) h
  omega

/-- Every starlike `D125`-tree has `n = 125` and `maxTransmission G ≥ 5457`. -/
theorem D125_starlike_ge {m : Nat} {G : SimpleGraph m}
    (hT : IsTree G) (hSeq : HasSegmentSequence G D125) (hB1 : numBranchVertices G = 1) :
    m = 125 ∧ 5457 ≤ maxTransmission G := by
  rcases starlike_maxTransmission_ge hT hSeq hB1 with ⟨hm, hbound⟩
  have h50 := hbound 50 (by simp [D125])
  have hval : segConst D125 + 50 * (D125.sum - 50) = 5457 := by decide
  have hsum : 1 + D125.sum = 125 := by decide
  exact ⟨by omega, by omega⟩

/-- Elementary 4-case arithmetic lower bound for any `(Δ, 2)`-`D125`-tree. -/
private theorem D125_twoBranch_arith {L M : Nat} {A B : List Nat}
    (hPerm : List.Perm D125 (L :: (A ++ B)))
    (hAlen : A.length ≥ 2) (hBlen : B.length ≥ 2)
    (hA : ∀ pA ∈ A, segConst D125 + L * B.sum + pA * (D125.sum - pA) ≤ M)
    (hB : ∀ pB ∈ B, segConst D125 + L * A.sum + pB * (D125.sum - pB) ≤ M) :
    5270 ≤ M := by
  have hC : segConst D125 = 1757 := by decide
  have hS : D125.sum = 124 := by decide
  rw [hC, hS] at hA hB
  by_cases hL50 : L = 50
  · subst hL50
    have hsum_AB : A.sum + B.sum = 74 := by
      have hs := perm_sum_eq hPerm
      simp only [hS, List.sum_cons, List.sum_append] at hs
      omega
    -- Core asymmetric case assuming `21 ∈ B`
    have hcore : ∀ (X Y : List Nat),
        List.Perm D125 (50 :: (X ++ Y)) →
        X.length ≥ 2 →
        X.sum + Y.sum = 74 →
        21 ∈ Y →
        (∀ pX ∈ X, 1757 + 50 * Y.sum + pX * (124 - pX) ≤ M) →
        (∀ pY ∈ Y, 1757 + 50 * X.sum + pY * (124 - pY) ≤ M) →
        5270 ≤ M := by
      intro X Y hP hXlen hXY h21Y hXb hYb
      have hY21 := hYb 21 h21Y
      by_cases hXsum : 27 ≤ X.sum
      · omega
      · -- `X.sum ≤ 26`; classify `max(X)` among `{10, 9, 1}`
        have hX_vals : ∀ x ∈ X, x = 10 ∨ x = 9 ∨ x = 1 := by
          intro x hx
          have hxD : x ∈ D125 := hP.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
          simp only [D125, List.mem_cons, List.not_mem_nil, or_false] at hxD
          rcases hxD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exfalso
            have hc := hP.count_eq (a := 50)
            simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_append] at hc
            have hcD : D125.count 50 = 1 := by decide
            have hpos := count_pos_of_mem hx
            omega
          · exfalso
            have hc := count_le_of_perm_cons_append hP 21
            have hcD : D125.count 21 = 1 := by decide
            have hp1 := count_pos_of_mem hx
            have hp2 := count_pos_of_mem h21Y
            omega
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inr rfl)
        by_cases h10 : 10 ∈ X
        · have hX10 := hXb 10 h10
          omega
        · by_cases h9 : 9 ∈ X
          · have hX9 := hXb 9 h9
            have hX_91 : ∀ x ∈ X, x = 9 ∨ x = 1 := fun x hx =>
              (hX_vals x hx).resolve_left (fun heq => h10 (heq ▸ hx))
            have hsumX := sum_eq_of_mem_two X 9 1 (by decide) hX_91
            have hc1 : X.count 1 ≤ 6 := by
              have h1 := count_le_of_perm_cons_append hP 1
              have hD1 : D125.count 1 = 6 := by decide
              omega
            -- Since `X.sum ≤ 26`, `X.count 9 ≤ 2`, so `X.sum ≤ 24`!
            omega
          · have hX_1 : ∀ x ∈ X, x = 1 := fun x hx =>
              ((hX_vals x hx).resolve_left (fun heq => h10 (heq ▸ hx))).resolve_left (fun heq => h9 (heq ▸ hx))
            rcases exists_mem_of_length_ge (by omega : 1 ≤ X.length) with ⟨x0, hx0⟩
            have h1in : 1 ∈ X := hX_1 x0 hx0 ▸ hx0
            have hX1 := hXb 1 h1in
            have hsumX := sum_eq_of_mem_one X 1 hX_1
            have hc1 : X.count 1 ≤ 6 := by
              have h1 := count_le_of_perm_cons_append hP 1
              have hD1 : D125.count 1 = 6 := by decide
              omega
            omega
    rcases perm_mem_split hPerm (by simp [D125] : 21 ∈ D125) (by decide) with h21A | h21B
    · have hP_swap : List.Perm D125 (50 :: (B ++ A)) :=
        hPerm.trans (List.perm_append_comm.cons 50)
      exact hcore B A hP_swap hBlen (by omega) h21A hB hA
    · exact hcore A B hPerm hAlen hsum_AB h21B hA hB
  · -- `L ≠ 50`: `50 ∈ A ∨ 50 ∈ B`, immediately giving `M ≥ 5457 ≥ 5270`
    rcases perm_mem_split hPerm (by simp [D125] : 50 ∈ D125) hL50 with h50A | h50B
    · have := hA 50 h50A; omega
    · have := hB 50 h50B; omega

/-- Every `(Δ, 2)`-`D125`-tree has `n = 125` and `maxTransmission G ≥ 5270`. -/
theorem D125_twoBranch_ge {m : Nat} {G : SimpleGraph m}
    (hT : IsTree G) (hSeq : HasSegmentSequence G D125) (hB2 : numBranchVertices G = 2) :
    m = 125 ∧ 5270 ≤ maxTransmission G := by
  rcases two_branch_maxTransmission_ge hT hSeq hB2 with ⟨hm, L, A, B, hPerm, hAlen, hBlen, hA, hB⟩
  have hsum : 1 + D125.sum = 125 := by decide
  exact ⟨by omega, D125_twoBranch_arith hPerm hAlen hBlen hA hB⟩

/-- Full formal disproof for `D125`: the 125-vertex `(Δ, 3)`-tree `T125` strictly beats
    EVERY `D125`-tree with `≤ 2` branch vertices (0, 1, or 2 branch vertices). -/
theorem disproof_D125 {m : Nat} {G : SimpleGraph m}
    (hT : IsTree G) (hSeq : HasSegmentSequence G D125) (hBle2 : numBranchVertices G ≤ 2) :
    m = 125 ∧
    5270 ≤ maxTransmission G ∧
    maxTransmission T125 < maxTransmission G ∧
    RemotenessLt T125 G := by
  have hT125 := T125_maxTransmission
  have hcases : numBranchVertices G = 0 ∨ numBranchVertices G = 1 ∨ numBranchVertices G = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exfalso
    have hle1 := zero_branch_seg_length_le_one hT hSeq h0
    have hlen : D125.length = 13 := by decide
    omega
  · rcases D125_starlike_ge hT hSeq h1 with ⟨hm, hM⟩
    exact ⟨hm, by omega, by omega, remotenessLt_of_eq_order hm (by decide) (by omega)⟩
  · rcases D125_twoBranch_ge hT hSeq h2 with ⟨hm, hM⟩
    exact ⟨hm, hM, by omega, remotenessLt_of_eq_order hm (by decide) (by omega)⟩

/-! ### Part 4: Second Counterexample — Fewest Distinct Lengths Reported (`n = 211`, `k = 10`, 4 distinct lengths) -/

def D211 : List Nat := [127, 42, 12, 12, 12, 1, 1, 1, 1, 1]

def spec211 : ThreeBranchSpec where
  L1 := 127
  L2 := 42
  P0 := [12, 12]
  P1 := [12]
  P2 := [1, 1, 1, 1, 1]
  hL1 := by decide
  hL2 := by decide
  hP0_len := by decide
  hP1_len := by decide
  hP2_len := by decide
  hP0_pos := by intro p hp; simp at hp; omega
  hP1_pos := by intro p hp; simp at hp; omega
  hP2_pos := by intro p hp; simp at hp; omega

abbrev T211 : SimpleGraph 211 := spec211.graph

private theorem perm_spec211_D211 :
    List.Perm (spec211.L1 :: spec211.L2 :: (spec211.P0 ++ spec211.P1 ++ spec211.P2)) D211 := by
  rw [List.perm_iff_count]
  intro x
  by_cases h127 : x = 127; · subst h127; decide
  by_cases h42 : x = 42; · subst h42; decide
  by_cases h12 : x = 12; · subst h12; decide
  by_cases h1 : x = 1; · subst h1; decide
  have hc1 : (spec211.L1 :: spec211.L2 :: (spec211.P0 ++ spec211.P1 ++ spec211.P2)).count x = 0 :=
    List.count_eq_zero.mpr (by simp [spec211, h127, h42, h12, h1])
  have hc2 : D211.count x = 0 :=
    List.count_eq_zero.mpr (by simp [D211, h127, h42, h12, h1])
  rw [hc1, hc2]

theorem T211_isTree : IsTree T211 := spec211.graph_isTree
theorem T211_numBranch : numBranchVertices T211 = 3 := spec211.numBranchVertices_eq_three
theorem T211_segSeq : HasSegmentSequence T211 D211 :=
  spec211.hasSegmentSequence D211 (by decide) perm_spec211_D211

theorem T211_maxTransmission : maxTransmission T211 = 19373 := by
  have hC : segConst D211 = 9270 := by decide
  have hS : D211.sum = 210 := by decide
  have hle : maxTransmission T211 ≤ 19373 := by
    apply spec211.maxTransmission_le D211 perm_spec211_D211 19373
    · intro p hp; simp only [spec211, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> (rw [hC, hS]; decide)
    · intro p hp; simp only [spec211, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; rw [hC, hS]; decide
    · intro p hp; simp only [spec211, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> (rw [hC, hS]; decide)
  have hge : 19373 ≤ maxTransmission T211 := by
    have h := spec211.maxTransmission_ge_P2 D211 perm_spec211_D211 (p := 1) (by simp [spec211])
    rw [hC, hS] at h
    exact Nat.le_trans (by decide) h
  omega

theorem disproof_D211 {m : Nat} {G : SimpleGraph m}
    (hT : IsTree G) (hSeq : HasSegmentSequence G D211) (hBle2 : numBranchVertices G ≤ 2) :
    m = 211 ∧
    19374 ≤ maxTransmission G ∧
    maxTransmission T211 < maxTransmission G ∧
    RemotenessLt T211 G := by
  have hT211 := T211_maxTransmission
  have hC : segConst D211 = 9270 := by decide
  have hS : D211.sum = 210 := by decide
  have hcases : numBranchVertices G = 0 ∨ numBranchVertices G = 1 ∨ numBranchVertices G = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exfalso
    have hle1 := zero_branch_seg_length_le_one hT hSeq h0
    have hlen : D211.length = 10 := by decide
    omega
  · rcases starlike_maxTransmission_ge hT hSeq h1 with ⟨hm, hbound⟩
    have h127 := hbound 127 (by simp [D211])
    rw [hC, hS] at h127
    rw [hS] at hm
    exact ⟨hm, by omega, by omega, remotenessLt_of_eq_order hm (by decide) (by omega)⟩
  · rcases two_branch_maxTransmission_ge hT hSeq h2 with ⟨hm, L, A, B, hPerm, hAlen, hBlen, hA, hB⟩
    rw [hS] at hm
    rw [hC, hS] at hA hB
    have hM : 19374 ≤ maxTransmission G := by
      by_cases hL127 : L = 127
      · subst hL127
        have hsum_AB : A.sum + B.sum = 83 := by
          have hs := perm_sum_eq hPerm
          simp only [hS, List.sum_cons, List.sum_append] at hs
          omega
        have hcore : ∀ (X Y : List Nat),
            List.Perm D211 (127 :: (X ++ Y)) →
            X.length ≥ 2 → X.sum + Y.sum = 83 → 42 ∈ Y →
            (∀ pX ∈ X, 9270 + 127 * Y.sum + pX * (210 - pX) ≤ maxTransmission G) →
            (∀ pY ∈ Y, 9270 + 127 * X.sum + pY * (210 - pY) ≤ maxTransmission G) →
            19374 ≤ maxTransmission G := by
          intro X Y hP hXlen hXY h42Y hXb hYb
          have hY42 := hYb 42 h42Y
          by_cases hXsum : 24 ≤ X.sum
          · omega
          · have hX_vals : ∀ x ∈ X, x = 12 ∨ x = 1 := by
              intro x hx
              have hxD : x ∈ D211 := hP.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
              simp only [D211, List.mem_cons, List.not_mem_nil, or_false] at hxD
              rcases hxD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exfalso
                have hc := hP.count_eq (a := 127)
                simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_append] at hc
                have hcD : D211.count 127 = 1 := by decide
                have hpos := count_pos_of_mem hx
                omega
              · exfalso
                have hc := count_le_of_perm_cons_append hP 42
                have hcD : D211.count 42 = 1 := by decide
                have hp1 := count_pos_of_mem hx
                have hp2 := count_pos_of_mem h42Y
                omega
              · exact Or.inl rfl
              · exact Or.inl rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact Or.inr rfl
              · exact Or.inr rfl
              · exact Or.inr rfl
              · exact Or.inr rfl
            have hsumX := sum_eq_of_mem_two X 12 1 (by decide) hX_vals
            have hc1 : X.count 1 ≤ 5 := by
              have h1 := count_le_of_perm_cons_append hP 1
              have hD1 : D211.count 1 = 5 := by decide
              omega
            by_cases h12 : 12 ∈ X
            · have hX12 := hXb 12 h12
              omega
            · have hX_1 : ∀ x ∈ X, x = 1 := fun x hx =>
                (hX_vals x hx).resolve_left (fun heq => h12 (heq ▸ hx))
              rcases exists_mem_of_length_ge (by omega : 1 ≤ X.length) with ⟨x0, hx0⟩
              have h1in : 1 ∈ X := hX_1 x0 hx0 ▸ hx0
              have hX1 := hXb 1 h1in
              have hsumX1 := sum_eq_of_mem_one X 1 hX_1
              omega
        rcases perm_mem_split hPerm (by simp [D211] : 42 ∈ D211) (by decide) with h42A | h42B
        · exact hcore B A (hPerm.trans (List.perm_append_comm.cons 127)) hBlen (by omega) h42A hB hA
        · exact hcore A B hPerm hAlen hsum_AB h42B hA hB
      · rcases perm_mem_split hPerm (by simp [D211] : 127 ∈ D211) hL127 with hA127 | hB127
        · have := hA 127 hA127; omega
        · have := hB 127 hB127; omega
    exact ⟨hm, hM, by omega, remotenessLt_of_eq_order hm (by decide) (by omega)⟩

/-! ### Part 5: Third Counterexample — Fewest Segments Reported (`k = 8`, `n = 580`, margin `= 1`) -/

def D580 : List Nat := [336, 193, 27, 10, 10, 1, 1, 1]

def spec580 : ThreeBranchSpec where
  L1 := 336
  L2 := 193
  P0 := [10, 10]
  P1 := [27]
  P2 := [1, 1, 1]
  hL1 := by decide
  hL2 := by decide
  hP0_len := by decide
  hP1_len := by decide
  hP2_len := by decide
  hP0_pos := by intro p hp; simp at hp; omega
  hP1_pos := by intro p hp; simp at hp; omega
  hP2_pos := by intro p hp; simp at hp; omega

abbrev T580 : SimpleGraph 580 := spec580.graph

private theorem perm_spec580_D580 :
    List.Perm (spec580.L1 :: spec580.L2 :: (spec580.P0 ++ spec580.P1 ++ spec580.P2)) D580 := by
  rw [List.perm_iff_count]
  intro x
  by_cases h336 : x = 336; · subst h336; decide
  by_cases h193 : x = 193; · subst h193; decide
  by_cases h27 : x = 27; · subst h27; decide
  by_cases h10 : x = 10; · subst h10; decide
  by_cases h1 : x = 1; · subst h1; decide
  have hc1 : (spec580.L1 :: spec580.L2 :: (spec580.P0 ++ spec580.P1 ++ spec580.P2)).count x = 0 :=
    List.count_eq_zero.mpr (by simp [spec580, h336, h193, h27, h10, h1])
  have hc2 : D580.count x = 0 :=
    List.count_eq_zero.mpr (by simp [D580, h336, h193, h27, h10, h1])
  rw [hc1, hc2]

theorem T580_isTree : IsTree T580 := spec580.graph_isTree
theorem T580_numBranch : numBranchVertices T580 = 3 := spec580.numBranchVertices_eq_three
theorem T580_segSeq : HasSegmentSequence T580 D580 :=
  spec580.hasSegmentSequence D580 (by decide) perm_spec580_D580

theorem T580_maxTransmission : maxTransmission T580 = 157045 := by
  have hC : segConst D580 = 75828 := by decide
  have hS : D580.sum = 579 := by decide
  have hle : maxTransmission T580 ≤ 157045 := by
    apply spec580.maxTransmission_le D580 perm_spec580_D580 157045
    · intro p hp; simp only [spec580, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> (rw [hC, hS]; decide)
    · intro p hp; simp only [spec580, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; rw [hC, hS]; decide
    · intro p hp; simp only [spec580, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> (rw [hC, hS]; decide)
  have hge : 157045 ≤ maxTransmission T580 := by
    have h := spec580.maxTransmission_ge_P2 D580 perm_spec580_D580 (p := 1) (by simp [spec580])
    rw [hC, hS] at h
    exact Nat.le_trans (by decide) h
  omega

theorem disproof_D580 {m : Nat} {G : SimpleGraph m}
    (hT : IsTree G) (hSeq : HasSegmentSequence G D580) (hBle2 : numBranchVertices G ≤ 2) :
    m = 580 ∧
    157046 ≤ maxTransmission G ∧
    maxTransmission T580 < maxTransmission G ∧
    RemotenessLt T580 G := by
  have hT580 := T580_maxTransmission
  have hC : segConst D580 = 75828 := by decide
  have hS : D580.sum = 579 := by decide
  have hcases : numBranchVertices G = 0 ∨ numBranchVertices G = 1 ∨ numBranchVertices G = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exfalso
    have hle1 := zero_branch_seg_length_le_one hT hSeq h0
    have hlen : D580.length = 8 := by decide
    omega
  · rcases starlike_maxTransmission_ge hT hSeq h1 with ⟨hm, hbound⟩
    have h336 := hbound 336 (by simp [D580])
    rw [hC, hS] at h336
    rw [hS] at hm
    exact ⟨hm, by omega, by omega, remotenessLt_of_eq_order hm (by decide) (by omega)⟩
  · rcases two_branch_maxTransmission_ge hT hSeq h2 with ⟨hm, L, A, B, hPerm, hAlen, hBlen, hA, hB⟩
    rw [hS] at hm
    rw [hC, hS] at hA hB
    have hM : 157046 ≤ maxTransmission G := by
      by_cases hL336 : L = 336
      · subst hL336
        have hsum_AB : A.sum + B.sum = 243 := by
          have hs := perm_sum_eq hPerm
          simp only [hS, List.sum_cons, List.sum_append] at hs
          omega
        have hcore : ∀ (X Y : List Nat),
            List.Perm D580 (336 :: (X ++ Y)) →
            X.length ≥ 2 → X.sum + Y.sum = 243 → 193 ∈ Y →
            (∀ pX ∈ X, 75828 + 336 * Y.sum + pX * (579 - pX) ≤ maxTransmission G) →
            (∀ pY ∈ Y, 75828 + 336 * X.sum + pY * (579 - pY) ≤ maxTransmission G) →
            157046 ≤ maxTransmission G := by
          intro X Y hP hXlen hXY h193Y hXb hYb
          have hY193 := hYb 193 h193Y
          by_cases hXsum : 20 ≤ X.sum
          · omega
          · have hX_vals : ∀ x ∈ X, x = 27 ∨ x = 10 ∨ x = 1 := by
              intro x hx
              have hxD : x ∈ D580 := hP.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
              simp only [D580, List.mem_cons, List.not_mem_nil, or_false] at hxD
              rcases hxD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exfalso
                have hc := hP.count_eq (a := 336)
                simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_append] at hc
                have hcD : D580.count 336 = 1 := by decide
                have hpos := count_pos_of_mem hx
                omega
              · exfalso
                have hc := count_le_of_perm_cons_append hP 193
                have hcD : D580.count 193 = 1 := by decide
                have hp1 := count_pos_of_mem hx
                have hp2 := count_pos_of_mem h193Y
                omega
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact Or.inr (Or.inr rfl)
              · exact Or.inr (Or.inr rfl)
            have h27 : 27 ∉ X := by
              intro h27in
              have hle : 27 ≤ X.sum := le_sum_of_mem h27in
              omega
            have hX_101 : ∀ x ∈ X, x = 10 ∨ x = 1 := fun x hx =>
              (hX_vals x hx).resolve_left (fun heq => h27 (heq ▸ hx))
            have hsumX := sum_eq_of_mem_two X 10 1 (by decide) hX_101
            have hc1 : X.count 1 ≤ 3 := by
              have h1 := count_le_of_perm_cons_append hP 1
              have hD1 : D580.count 1 = 3 := by decide
              omega
            by_cases h10 : 10 ∈ X
            · have hX10 := hXb 10 h10
              omega
            · have hX_1 : ∀ x ∈ X, x = 1 := fun x hx =>
                (hX_101 x hx).resolve_left (fun heq => h10 (heq ▸ hx))
              rcases exists_mem_of_length_ge (by omega : 1 ≤ X.length) with ⟨x0, hx0⟩
              have h1in : 1 ∈ X := hX_1 x0 hx0 ▸ hx0
              have hX1 := hXb 1 h1in
              have hsumX1 := sum_eq_of_mem_one X 1 hX_1
              omega
        rcases perm_mem_split hPerm (by simp [D580] : 193 ∈ D580) (by decide) with h193A | h193B
        · exact hcore B A (hPerm.trans (List.perm_append_comm.cons 336)) hBlen (by omega) h193A hB hA
        · exact hcore A B hPerm hAlen hsum_AB h193B hA hB
      · rcases perm_mem_split hPerm (by simp [D580] : 336 ∈ D580) hL336 with hA336 | hB336
        · have := hA 336 hA336; omega
        · have := hB 336 hB336; omega
    exact ⟨hm, hM, by omega, remotenessLt_of_eq_order hm (by decide) (by omega)⟩

/-! ### Part 6: Headline Refutation of Conjecture 4.4 (arXiv:2611.27685) -/

/-- **Main Theorem (Disproof of Conjecture 4.4 of Allie–Du Preez–Hefty–Mafunda, arXiv:2611.27685):**
    There exists a segment sequence `D` and a `(Δ, 3)`-`D`-tree `T*` (with `3` branch vertices)
    whose remoteness is strictly smaller than the remoteness of EVERY `D`-tree with at most
    `2` branch vertices (in particular, every starlike `D`-tree and every `(Δ, 2)`-`D`-tree). -/
theorem conjecture_allie_et_al_false :
    ∃ (D : List Nat) (nStar : Nat) (TStar : SimpleGraph nStar),
      IsTree TStar ∧
      HasSegmentSequence TStar D ∧
      numBranchVertices TStar = 3 ∧
      ∀ (m : Nat) (G : SimpleGraph m),
        IsTree G → HasSegmentSequence G D → numBranchVertices G ≤ 2 →
        RemotenessLt TStar G :=
  ⟨D125, 125, T125, T125_isTree, T125_segSeq, T125_numBranch,
    fun _ _ hT hSeq hBle2 => (disproof_D125 hT hSeq hBle2).2.2.2⟩

end Remoteness
