import BoundedSuffix

namespace VincularFrontier

theorem seed_symmetry_zero (k : Nat) :
    (wholeCuts (seedDesc k 0)).Perm ((wholeCuts (seedDesc k 0)).map Prod.swap) := by
  apply List.perm_iff_count.mpr
  intro ⟨p,q⟩
  have all (a b : Nat) :
      seedMatrix k 0 a b=if a+b=k then 1 else 0 := by
    by_cases e : a+b=k
    · rw [ite_eq_left e,seedMatrix,count_wholeCuts_on_boundary k 0 a b (by omega),
        diagonalSum_below k a b (by omega)]
    · rw [ite_eq_right e]
      by_cases d : a+b<k
      · exact seedMatrix_at_initial_lower _ _ _ d
      · exact seedMatrix_support _ _ _ _ (by omega)
  simp only [List.count_eq_countP,List.countP_map]
  have eq : ((wholeCuts (seedDesc k 0)).countP ((fun x=>x==(p,q)) ∘ Prod.swap)) =
      seedMatrix k 0 q p := by
    unfold seedMatrix
    rw [List.count_eq_countP]
    apply List.countP_congr
    rintro ⟨a,b⟩ _
    simp only [Function.comp_apply,Prod.swap,beq_iff_eq,Prod.mk.injEq]
    exact and_comm
  rw [eq]
  change seedMatrix k 0 p q=seedMatrix k 0 q p
  rw [all,all,Nat.add_comm p q]

theorem seed_symmetry_step_of_conservation (k n : Nat)
    (ih : (wholeCuts (seedDesc k n)).Perm ((wholeCuts (seedDesc k n)).map Prod.swap))
    (H : ∀ p q, 0<p → 0<q →
      seedCumulative k n (p-1) (q+1)=seedExtra k n (p-1) q+seedCumulative k n 0 (p+q)) :
    (wholeCuts (seedDesc k (n+1))).Perm ((wholeCuts (seedDesc k (n+1))).map Prod.swap) := by
  apply List.perm_iff_count.mpr
  intro ⟨p,q⟩
  have eq : (((wholeCuts (seedDesc k (n+1))).map Prod.swap).count (p,q)) =
      seedMatrix k (n+1) q p := by
    rw [seedMatrix,List.count_eq_countP,List.count_eq_countP,List.countP_map]
    apply List.countP_congr
    rintro ⟨a,b⟩ _
    simp only [Function.comp_apply,Prod.swap,beq_iff_eq,Prod.mk.injEq]
    exact and_comm
  rw [eq]
  change seedMatrix k (n+1) p q=seedMatrix k (n+1) q p
  by_cases ep : p=0
  · subst p
    exact seedMatrix_axes _ _ _
  · by_cases eq : q=0
    · subst q
      exact (seedMatrix_axes _ _ _).symm
    · have pp : 0<p := by omega
      have qq : 0<q := by omega
      have A := seed_conservation_transfer k n p q pp qq
      have B := seed_conservation_transfer k n q p qq pp
      rw [H p q pp qq] at A
      rw [H q p qq pp] at B
      have S (p q : Nat) : seedCumulative k n p q=seedCumulative k n q p := cumulative_symm _ ih p q
      rw [S q p,S q (p-1),S (q-1) p,Nat.add_comm q p] at B
      omega

def DepthSymmetry (n : Nat) : Prop :=
  ∀ k d, d≤n → (wholeCuts (seedDesc k d)).Perm ((wholeCuts (seedDesc k d)).map Prod.swap)

theorem wholeCuts_cumulative_as_sum (L : List (List Nat)) (p q : Nat) :
    cutCumulative (wholeCuts L) p q=(L.map (fun b=>rowCumulative b p q)).sum := by
  unfold cutCumulative wholeCuts rowCumulative
  rw [List.countP_flatMap]
  rfl

theorem terminal_future_if_deflated_cut_symm (p : Nat) (hp : 0<p) (L : List (List Nat))
    (v : ∀ b∈L, PositiveBlocks b)
    (H : (wholeCuts (L.map deflateEnd)).Perm ((wholeCuts (L.map deflateEnd)).map Prod.swap)) :
    (L.map (fun b=>rowDiscrepancy b p 1)).sum=0 := by
  have e := cumulative_symm _ H (p-1) 0
  rw [wholeCuts_cumulative_as_sum,wholeCuts_cumulative_as_sum,List.map_map,List.map_map] at e
  have eq : L.map (fun b=>rowDiscrepancy b p 1) =
      L.map (fun b=>(rowCumulative (deflateEnd b) (p-1) 0 : Int)-
        rowCumulative (deflateEnd b) 0 (p-1) -(0:Nat)) := by
    apply List.map_congr_left
    intro b hb
    simpa using terminal_residual_deflate b p hp (v b hb)
  rw [eq,int_sum_sub_nat]
  change ((L.map ((fun b=>rowCumulative b (p-1) 0) ∘ deflateEnd)).sum : Int) -
      ((L.map ((fun b=>rowCumulative b 0 (p-1)) ∘ deflateEnd)).sum : Nat) -
      ((L.map (fun _=>0)).sum : Nat)=0
  rw [sum_zero_map,e]
  simp

theorem terminal_future_if_depth (p : Nat) (hp : 0<p) (b : List Nat)
    (vb : PositiveBlocks b) (hb : b≠[]) (k : Nat)
    (hk : deflateEnd b=List.replicate k 1) (n : Nat)
    (H : DepthSymmetry n) :
    futureSum (fun u=>rowDiscrepancy u p 1) [b] n=0 := by
  apply terminal_future_if_deflated_cut_symm p hp
  · intro c hc
    have e : ∀ x∈[b], PositiveBlocks x ∧ x≠[] := by
      intro x hx
      simp at hx
      subst x
      exact ⟨vb,hb⟩
    exact (iterate_valid [b] n e c hc).1
  · exact cut_pool_symm_deflated b vb hb k hk n H

theorem terminal_future_one (p : Nat) (hp : 0<p) (a n : Nat) (H : DepthSymmetry n) :
    futureSum (fun u=>rowDiscrepancy u p 1) [[a]] n=0 := by
  cases a with
  | zero =>
    cases n with
    | zero =>
      simp [futureSum,iteratePool,rowDiscrepancy,
        generalExtra,rowCumulative_as_sum,cutAt,prefMax,startRows,show List.range 1=[0] from rfl]
    | succ n =>
      change futureSum (fun u=>rowDiscrepancy u p 1) [[2]] n=0
      exact terminal_future_if_depth p hp [2] (by intro x hx; simp at hx; omega) (by decide) 1 rfl n
        (fun k d hd=>H k d (by omega))
  | succ a =>
    have v : PositiveBlocks [a+1] := by
      intro b hb
      simp at hb
      omega
    exact terminal_future_if_depth p hp [a+1] v (by simp) a (by simp [deflateEnd]) n H

theorem terminal_future_decreasing (p : Nat) (hp : 0<p) (k n : Nat) (H : DepthSymmetry n) :
    futureSum (fun u=>rowDiscrepancy u p 1) [List.replicate k 1] n=0 := by
  cases k with
  | zero =>
    cases n with
    | zero =>
      change rowDiscrepancy [] p 1+0=0
      rw [rowDiscrepancy_above_len [] _ _ (by decide)]
      rfl
    | succ n =>
      change futureSum (fun u=>rowDiscrepancy u p 1) [[1]] n=0
      exact terminal_future_one p hp 1 n (fun k d hd=>H k d (by omega))
  | succ k =>
    have eq : List.replicate (k+1) 1=List.replicate k 1++[1] := by
      exact (List.replicate_append_replicate (n:=k) (m:=1) (a:=1)).symm
    have pos : PositiveBlocks (List.replicate (k+1) 1) := by
      intro x hx
      exact (List.mem_replicate.mp hx).2 ▸ Nat.zero_lt_succ 0
    apply terminal_future_if_depth p hp _ pos (by simp) k _ n H
    rw [eq,deflate_append_last]
    simp

theorem decreasing_seed_cut_symmetry (n : Nat) : DepthSymmetry n := by
  induction n with
  | zero =>
    intro k d hd
    have e : d=0 := by omega
    subst d
    exact seed_symmetry_zero k
  | succ n ih =>
    intro k d hd
    by_cases e : d≤n
    · exact ih k d e
    · have dEq : d=n+1 := by omega
      subst d
      apply seed_symmetry_step_of_conservation k n (ih k n (Nat.le_refl _))
      intro p q hp hq
      apply seed_conservation_if_terminal_bounded p k n q hq
      · intro a d hd
        exact terminal_future_one p hp a d (fun k d' hd'=>ih k d' (by omega))
      · intro k
        exact terminal_future_decreasing p hp k n ih

theorem vincular_projected_counts (n : Nat) : (aGeneration n).length=(compositions n).length :=
  counts_if_decreasing_seed_symmetry (fun k d=>decreasing_seed_cut_symmetry d k d (Nat.le_refl _)) n

end VincularFrontier
