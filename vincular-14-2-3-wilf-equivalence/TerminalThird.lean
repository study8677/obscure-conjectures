import SuffixConservation

namespace VincularFrontier

theorem rowCumulative_q_one (b : List Nat) : rowCumulative b 0 1=b.sum := by
  induction b with
  | nil => exact rowCumulative_above_len [] 0 1 (by decide)
  | cons a t ih =>
    rw [rowCumulative_cons]
    simp [ih,Nat.add_comm]

theorem rowCumulative_three_last_two (u : List Nat) (a b : Nat) :
    rowCumulative (u++[a,b]) 0 3=u.sum := by
  induction u with
  | nil => exact rowCumulative_above_len [a,b] 0 3 (by simp)
  | cons x u ih =>
    rw [List.cons_append,rowCumulative_cons]
    simp only [Nat.zero_sub,Nat.sub_zero,List.length_append,List.length_cons,List.length_nil]
    have h : 3≤1+(u.length+2) := by omega
    simp [h,ih,Nat.add_comm]

theorem rowCutsAux_shift_one (i : Nat) (t : List Nat) :
    retainedCutsAux (i+1) t=(retainedCutsAux i t).map (fun x=>(x.1+1,x.2)) := by
  induction t generalizing i with
  | nil => rfl
  | cons a t ih =>
    simp only [retainedCutsAux,List.map_append,List.map_map,ih (i+1)]
    congr 1
    apply List.map_congr_left
    intro j _
    simp [show i+1+j=i+j+1 by omega]

theorem rowCuts_cons (a : Nat) (t : List Nat) :
    rowCuts (a::t) = ((List.range a).map (fun j=>(j,t.length+1))) ++
      (rowCuts t).map (fun x=>(x.1+1,x.2)) := by
  simp only [rowCuts,retainedCuts,retainedCutsAux,List.map_append,List.map_map]
  rw [show retainedCutsAux 1 t= (retainedCutsAux 0 t).map (fun x=>(x.1+1,x.2)) from
    rowCutsAux_shift_one 0 t,List.map_map]
  simp [Function.comp_def]

theorem rowMatrix_one_cons (a : Nat) (t : List Nat) (q : Nat) :
    rowMatrix (a::t) 1 q = (if 1<a ∧ q=t.length+1 then 1 else 0) + rowMatrix t 0 q := by
  rw [rowMatrix,rowCuts_cons,List.count_append]
  have right : ((rowCuts t).map (fun x=>(x.1+1,x.2))).count (1,q)=rowMatrix t 0 q := by
    rw [rowMatrix,List.count_eq_countP,List.count_eq_countP,List.countP_map]
    apply List.countP_congr
    rintro ⟨x,y⟩ _
    simp [Function.comp_apply,Prod.mk.injEq]
  rw [right]
  congr 1
  by_cases e : q=t.length+1
  · rw [List.count_eq_countP,List.countP_map]
    have h : (fun x => ((x,t.length+1)==(1,q)))=(fun x=>x==1) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [e,Prod.mk.injEq]
    change ((List.range a).countP (fun x=>((x,t.length+1)==(1,q))))=_
    rw [h,←List.count_eq_countP,List.Nodup.count List.nodup_range]
    simp [e]
  · rw [ite_eq_right (fun h=>e h.2),List.count_eq_zero]
    intro h
    obtain ⟨d,_,e'⟩ := List.mem_map.mp h
    exact e (congrArg Prod.snd e').symm

theorem rowMatrix_one_terminal_long (t : List Nat) (v : PositiveBlocks t) (h : 2<t.length) :
    rowMatrix t 1 1=0 := by
  cases t with
  | nil => simp at h
  | cons a t =>
    have vt : PositiveBlocks t := fun x hx=>v x (List.mem_cons_of_mem _ hx)
    have e : 1≠t.length := by simp only [List.length_cons] at h; omega
    have o : t≠[] := by intro z; simp [z] at h
    simp [rowMatrix_one_cons,rowMatrix_zero t vt,e,o]

theorem generalExtra_two_final_pair (b c : Nat) :
    generalExtra [b,c] 2 1= if 1<c then b-1 else 0 := by
  have z : rowMatrix [] 1 1=0 := rowMatrix_above_len [] _ _ (by decide)
  have z' : rowMatrix [] 0 1=0 := rowMatrix_above_len [] _ _ (by decide)
  have e : generalExtra [] 2 1=0 := generalExtra_above_len [] _ _ (by decide)
  change generalExtra (b::[c]) 2 1=_
  rw [generalExtra_cons,generalExtra_cons,e]
  simp only [show 2-1=1 by decide,show 0<2 by decide,ite_true,z,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
  rw [rowMatrix_one_cons,z']
  simp
  split <;> simp

theorem terminal_extra_two (u : List Nat) (a b c : Nat)
    (vu : PositiveBlocks (u++[a,b,c])) :
    generalExtra (u++[a,b,c]) 2 1=(a-1)+(if 1<c then b-1 else 0) := by
  induction u with
  | nil =>
    have vc : 0<c := vu c (by simp)
    have vp : PositiveBlocks [c] := by
      intro x hx
      have e : x=c := by simpa using hx
      rwa [e]
    have z : rowMatrix [c] 0 1=1 := by rw [rowMatrix_zero _ vp]; rfl
    have E : rowMatrix [b,c] 1 1=1 := by
      rw [rowMatrix_one_cons,z]
      simp
    change generalExtra (a::[b,c]) 2 1=_
    rw [generalExtra_cons,generalExtra_two_final_pair]
    simp only [show 0<2 by decide,ite_true,show 2-1=1 by decide,E,Nat.mul_one]
    omega
  | cons x u ih =>
    have v : PositiveBlocks (u++[a,b,c]) := fun d hd=>vu d (List.mem_cons_of_mem _ hd)
    rw [List.cons_append,generalExtra_cons,ih v]
    simp only [show 0<2 by decide,ite_true,show 2-1=1 by decide]
    rw [rowMatrix_one_terminal_long _ v (by simp),Nat.mul_zero,Nat.add_zero]

theorem rowCumulative_two_at_one (a b : Nat) (u : List Nat) :
    rowCumulative (a::b::u) 2 1 = (a-2)+(b-1)+u.sum := by
  repeat rw [rowCumulative_cons]
  simp [rowCumulative_q_one,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem terminal_third_long (u : List Nat) (a b c : Nat)
    (vu : PositiveBlocks (u++[a,b,c])) :
    rowDiscrepancy (u++[a,b,c]) 3 1 =
      (if c=1 then (b-1 : Nat) else 0 : Int) -
        (if 2≤((u++[a,b,c]).headD 1) then 1 else 0) := by
  have split : u++[a,b,c]=(u++[a,b])++[c] := by simp [List.append_assoc]
  have hC : rowCumulative (u++[a,b,c]) 2 2=rowCumulative (u++[a,b]) 2 1 := by
    rw [split]
    exact rowCumulative_append_shift _ _ _ _ (by decide : 0<1)
  have hD : rowCumulative (u++[a,b,c]) 0 4=u.sum := by
    rw [split]
    rw [show 4=3+[c].length by rfl,rowCumulative_append_shift _ _ _ _ (by decide),
      rowCumulative_three_last_two]
  have cb (x y : Nat) (t : List Nat)
      (h : u++[a,b]=x::y::t)
      (hu : PositiveBlocks (x::y::t)) :
      ((rowCumulative (u++[a,b]) 2 1 : Nat) : Int)=
        (u.sum : Int)+a+b-2-(if 2≤((u++[a,b,c]).headD 1) then 1 else 0) := by
    have x0 := hu x List.mem_cons_self
    have y0 := hu y (by simp)
    have he := congrArg List.sum h
    simp only [List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at he
    have headEq : (u++[a,b,c]).headD 1=x := by rw [split,h]; rfl
    rw [h,rowCumulative_two_at_one,headEq]
    split <;> omega
  have vc : 0<c := vu c (by simp)
  have vb : 0<b := vu b (by simp)
  have vu' : PositiveBlocks (u++[a,b]) := by
    intro x hx
    apply vu x
    rw [split,List.mem_append]
    exact Or.inl hx
  have eqn : ((rowCumulative (u++[a,b]) 2 1 : Nat) : Int)=
        (u.sum : Int)+a+b-2-(if 2≤((u++[a,b,c]).headD 1) then 1 else 0) := by
    cases hu : u++[a,b] with
    | nil => have h := congrArg List.length hu; simp at h
    | cons x t =>
      cases ht : t with
      | nil => have h := congrArg List.length hu; simp [ht] at h
      | cons y z =>
        rw [ht] at hu
        simpa only [hu] using cb x y z hu (hu ▸ vu')
  unfold rowDiscrepancy
  change (rowCumulative (u++[a,b,c]) 2 2 : Int) - generalExtra (u++[a,b,c]) 2 1 -
    rowCumulative (u++[a,b,c]) 0 4 = _
  rw [hC,hD,eqn,terminal_extra_two u a b c vu]
  have va : 0<a := vu a (by simp)
  by_cases ce : c=1
  · simp only [ce,ite_true,show ¬1<1 by omega,ite_false,Nat.add_zero]
    omega
  · have e : 1<c := by omega
    simp [ce,e]
    omega


theorem terminal_third_pair (b c : Nat) (hb : 0<b) (hc : 0<c) :
    rowDiscrepancy [b,c] 3 1 =
      (if c=1 then (b-1 : Nat) else 0 : Int) - (if 2≤b then 1 else 0) := by
  have hC : rowCumulative [b,c] 2 2=b-2 := by
    have e := rowCumulative_append_shift [b] [c] 2 1 (by decide)
    change rowCumulative [b,c] 2 2 = rowCumulative [b] 2 1 at e
    rw [e,rowCumulative_cons,rowCumulative_above_len [] 1 1 (by decide)]
    simp
  have hD : rowCumulative [b,c] 0 4=0 := rowCumulative_above_len _ _ _ (by simp)
  unfold rowDiscrepancy
  change (rowCumulative [b,c] 2 2 : Int) - generalExtra [b,c] 2 1 - rowCumulative [b,c] 0 4=_
  rw [hC,hD,generalExtra_two_final_pair]
  by_cases e : c=1
  · simp only [e,ite_true,show ¬1<1 by omega,ite_false,Int.ofNat_zero,Int.sub_zero]
    split <;> omega
  · simp only [e,show 1<c by omega,ite_true,ite_false,Int.ofNat_zero,Int.sub_zero]
    split <;> omega

theorem terminal_third_prefix (u : List Nat) (b c : Nat)
    (v : PositiveBlocks (u++[b,c])) :
    rowDiscrepancy (u++[b,c]) 3 1 =
      (if c=1 then (b-1 : Nat) else 0 : Int) -
        (if 2≤(u++[b,c]).headD 1 then 1 else 0) := by
  rcases List.eq_nil_or_concat u with rfl | ⟨u,a,rfl⟩
  ·
    simpa using terminal_third_pair b c (v b (by simp)) (v c (by simp))
  · rw [List.concat_eq_append] at v ⊢
    simp only [List.append_assoc,List.singleton_append] at v ⊢
    exact terminal_third_long u a b c v

theorem row_third_with_suffix (u s : List Nat) (b c : Nat)
    (v : PositiveBlocks (u++[b,c]++s)) :
    rowDiscrepancy (u++[b,c]++s) 3 (1+s.length) =
      (if c=1 then (b-1 : Nat) else 0 : Int) -
        (if 2≤(u++[b,c]).headD 1 then 1 else 0) := by
  rw [rowDiscrepancy_append _ _ _ _ (by decide)]
  exact terminal_third_prefix u b c (fun x h=>v x (List.mem_append.mpr (Or.inl h)))

end VincularFrontier
