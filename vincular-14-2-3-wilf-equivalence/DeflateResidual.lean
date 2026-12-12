import DeflateGrowth
import TerminalThird

namespace VincularFrontier

theorem ones_cumulative_p (k j : Nat) :
    rowCumulative (List.replicate k 1) j 0=k+1-j := by
  induction k generalizing j with
  | zero =>
    simp [rowCumulative_as_sum,show List.range 1=[0] from rfl,prefMax,cutAt]
    split <;> omega
  | succ k ih =>
    rw [List.replicate_succ,rowCumulative_cons,ih]
    simp only [Nat.zero_le,ite_true]
    omega

theorem ones_cumulative_q (k j : Nat) :
    rowCumulative (List.replicate k 1) 0 j=k+1-j := by
  induction k with
  | zero =>
    simp [rowCumulative_as_sum,show List.range 1=[0] from rfl,prefMax,cutAt]
    split <;> omega
  | succ k ih =>
    rw [List.replicate_succ,rowCumulative_cons]
    simp only [Nat.zero_sub,List.length_replicate,ih]
    split <;> omega

theorem rowMatrix_terminal (u : List Nat) (c p : Nat) :
    rowMatrix (u++[c]) p 1=if u.length≤p ∧ p<u.length+c then 1 else 0 := by
  induction u generalizing p with
  | nil =>
    rw [List.nil_append,rowMatrix,rowCuts_cons,List.count_append]
    have z : ((rowCuts []).map (fun x=>(x.1+1,x.2))).count (p,1)=0 := by
      simp [rowCuts,retainedCuts,retainedCutsAux]
    rw [z,Nat.add_zero,List.count_eq_countP,List.countP_map]
    have h : (fun x=>((x,1)==(p,1)))=(fun x=>x==p) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [Prod.mk.injEq]
    change ((List.range c).countP (fun x=>((x,1)==(p,1))))=_
    rw [h,←List.count_eq_countP,List.Nodup.count List.nodup_range]
    simp
  | cons a u ih =>
    rw [List.cons_append,rowMatrix,rowCuts_cons,List.count_append]
    have z : (((List.range a).map (fun j=>(j,(u++[c]).length+1)))).count (p,1)=0 := by
      apply List.count_eq_zero.mpr
      intro h
      obtain ⟨d,_,hh⟩ := List.mem_map.mp h
      have ee := congrArg Prod.snd hh
      simp at ee
    rw [z,Nat.zero_add]
    cases p with
    | zero =>
      have ez : ((rowCuts (u++[c])).map (fun x=>(x.1+1,x.2))).count (0,1)=0 := by
        apply List.count_eq_zero.mpr
        intro h
        obtain ⟨d,_,hh⟩ := List.mem_map.mp h
        have ee := congrArg Prod.fst hh
        simp at ee
      simp [ez]
    | succ p =>
      have eq : ((rowCuts (u++[c])).map (fun x=>(x.1+1,x.2))).count (p+1,1) =
          rowMatrix (u++[c]) p 1 := by
        rw [rowMatrix,List.count_eq_countP,List.count_eq_countP,List.countP_map]
        apply List.countP_congr
        rintro ⟨x,y⟩ _
        simp [Function.comp_apply,Prod.mk.injEq]
      rw [eq,ih]
      simp only [List.length_cons,Nat.succ_le_succ_iff]
      have e : p+1<u.length+1+c ↔ p<u.length+c := by omega
      simp [e]

theorem terminal_prefix_axis (u : List Nat) (c j : Nat) (hc : 0<c) :
    rowCumulative (u++List.replicate (c-1) 1) j 0 =
      rowCumulative u j 1+(c-(j-u.length)) := by
  induction u generalizing j with
  | nil =>
    rw [List.nil_append,ones_cumulative_p,rowCumulative_above_len [] j 1 (by decide)]
    simp [show c-1+1=c by omega]
  | cons a u ih =>
    rw [List.cons_append,rowCumulative_cons,rowCumulative_cons]
    simp only [Nat.zero_le,ite_true, List.length_cons]
    have h : 1≤u.length+1 := by omega
    rw [ite_eq_left h,ih]
    omega

theorem terminal_suffix_axis (u : List Nat) (c j : Nat) (hc : 0<c) (v : PositiveBlocks u) :
    rowCumulative (u++List.replicate (c-1) 1) 0 j =
      rowCumulative (u++[c]) 0 (j+2) + generalExtra (u++[c]) j 1 + (c-(j-u.length)) := by
  induction u with
  | nil =>
    rw [List.nil_append,List.nil_append,ones_cumulative_q,rowCumulative_above_len [c] 0 _ (by simp)]
    have h : generalExtra [c] j 1=0 := by
      rw [generalExtra_cons,generalExtra_above_len [] _ _ (by decide),rowMatrix_above_len [] _ _ (by decide)]
      simp
    rw [h]
    simp [show c-1+1=c by omega]
  | cons a u ih =>
    have ha := v a List.mem_cons_self
    have vt : PositiveBlocks u := fun x h=>v x (List.mem_cons_of_mem _ h)
    rw [List.cons_append,List.cons_append,rowCumulative_cons,rowCumulative_cons,generalExtra_cons]
    simp only [Nat.zero_sub,Nat.sub_zero,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil,ih vt,rowMatrix_terminal]
    by_cases h : j≤u.length
    · have h₁ : j≤u.length+(c-1)+1 := by omega
      have h₂ : j+2≤u.length+(0+1)+1 := by omega
      have h₃ : ¬(0<j ∧ u.length≤j-1 ∧ j-1<u.length+c) := by omega
      by_cases hj : 0<j
      · simp only [h₁,h₂,ite_true,hj]
        have hh : ¬(u.length≤j-1 ∧ j-1<u.length+c) := fun z=>h₃ ⟨hj,z⟩
        rw [ite_eq_right hh,Nat.mul_zero]
        omega
      · simp only [h₁,h₂,ite_true,hj,ite_false]
        omega
    · by_cases h' : j≤u.length+c
      · have h₁ : j≤u.length+(c-1)+1 := by omega
        have h₂ : ¬j+2≤u.length+(0+1)+1 := by omega
        have h₃ : u.length≤j-1 ∧ j-1<u.length+c := by omega
        simp only [h₁,h₂,ite_true,ite_false,show 0<j by omega,h₃,and_self,Nat.mul_one]
        omega
      · have h₁ : ¬j≤u.length+(c-1)+1 := by omega
        have h₂ : ¬j+2≤u.length+(0+1)+1 := by omega
        have h₃ : ¬(u.length≤j-1 ∧ j-1<u.length+c) := by omega
        simp only [h₁,h₂,ite_false,show 0<j by omega,ite_true,h₃,Nat.mul_zero]
        omega

theorem terminal_residual_deflate (b : List Nat) (p : Nat) (hp : 0<p) (v : PositiveBlocks b) :
    rowDiscrepancy b p 1 =
      (rowCumulative (deflateEnd b) (p-1) 0 : Int) - rowCumulative (deflateEnd b) 0 (p-1) := by
  rcases List.eq_nil_or_concat b with rfl | ⟨u,c,rfl⟩
  · rw [rowDiscrepancy_above_len [] _ _ (by decide)]
    cases p with
    | zero => simp [deflateEnd]
    | succ p =>
      cases p with
      | zero => simp [deflateEnd]
      | succ p =>
        simp only [deflateEnd,Nat.add_sub_cancel]
        rw [rowCumulative_above_len [] 0 _ (by simp)]
        simp [rowCumulative_as_sum,show List.range 1=[0] from rfl,prefMax,cutAt]
  · have hc := v c (by simp [List.concat_eq_append])
    have vu : PositiveBlocks u := fun x hx=>v x (by rw [List.concat_eq_append]; exact List.mem_append.mpr (Or.inl hx))
    rw [List.concat_eq_append,deflate_append_last,rowDiscrepancy,terminal_prefix_axis _ _ _ hc,
      terminal_suffix_axis _ _ _ hc vu]
    have e := rowCumulative_append_shift u [c] (p-1) 1 (by decide)
    change rowCumulative (u++[c]) (p-1) 2=rowCumulative u (p-1) 1 at e
    rw [e]
    have ep : p-1+2=p+1 := by omega
    rw [ep]
    push_cast
    omega

end VincularFrontier
