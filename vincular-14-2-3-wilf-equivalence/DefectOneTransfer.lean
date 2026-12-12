import TwoCutTransfer

namespace VincularFrontier

theorem cut_offset_members (b : List Nat) (j : Nat) (hj : j≤b.sum) :
    cutAt b j∈retainedCutsAux 0 b := by
  rw [cuts_by_offsets]
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),by simp⟩

theorem offset_bound (b : List Nat) (hb : PositiveBlocks b) (j : Nat) (hj : j≤b.sum) :
    prefMax b j+(cutAt b j).2.length≤b.sum := by
  have h := cut_offset_members b j hj
  have w := retained_total_le 0 b (cutAt b j) hb h
  have qp := retained_positive b hb 0 (cutAt b j) h
  have z := (all_ones_of_length_sum _ qp).1
  rw [cutAt_first] at w
  omega

theorem firstCompleted_slack (b : List Nat) (hb : PositiveBlocks b) (j : Nat) (hj : j≤b.sum) :
    firstCompleted b j + prefMax b j + (cutAt b j).2.length ≤ b.sum+1 := by
  cases b with
  | nil => simp [firstCompleted,prefMax,cutAt]
  | cons a t =>
    by_cases aj : a≤j
    · have v := offset_bound t (fun x hx=>hb x (List.mem_cons_of_mem _ hx)) (j-a)
        (by change j≤a+t.sum at hj; omega)
      rw [firstCompleted,ite_eq_left aj,prefMax,ite_eq_left aj,cutAt,ite_eq_right (show ¬j<a by omega)]
      change a+(1+prefMax t (j-a))+(cutAt t (j-a)).2.length≤a+t.sum+1
      omega
    · have e := offset_bound (a::t) hb j hj
      rw [firstCompleted,ite_eq_right aj]
      omega

theorem secondCompleted_slack (b : List Nat) (hb : PositiveBlocks b) (j : Nat) (hj : j≤b.sum) :
    secondCompleted b j + prefMax b j + (cutAt b j).2.length ≤ b.sum+1 := by
  cases b with
  | nil => simp [secondCompleted,prefMax,cutAt]
  | cons a t =>
    by_cases aj : a≤j
    · have v := firstCompleted_slack t (fun x hx=>hb x (List.mem_cons_of_mem _ hx)) (j-a)
        (by change j≤a+t.sum at hj; omega)
      have ha := hb a List.mem_cons_self
      rw [secondCompleted,ite_eq_left aj,prefMax,ite_eq_left aj,cutAt,ite_eq_right (show ¬j<a by omega)]
      change firstCompleted t (j-a)+(1+prefMax t (j-a))+(cutAt t (j-a)).2.length≤a+t.sum+1
      omega
    · have e := offset_bound (a::t) hb j hj
      rw [secondCompleted,ite_eq_right aj]
      omega

theorem firstCompleted_positive (b : List Nat) (hb : PositiveBlocks b) (j : Nat) :
    0<firstCompleted b j := by
  cases b with
  | nil => simp [firstCompleted]
  | cons a t =>
    have h := hb a List.mem_cons_self
    by_cases g : a≤j
    · simpa only [firstCompleted,ite_eq_left g] using h
    · simp [firstCompleted,ite_eq_right g]

theorem secondCompleted_positive (b : List Nat) (hb : PositiveBlocks b) (j : Nat) :
    0<secondCompleted b j := by
  cases b with
  | nil => simp [secondCompleted]
  | cons a t =>
    by_cases g : a≤j
    · simp only [secondCompleted,ite_eq_left g]
      exact firstCompleted_positive t (fun x hx=>hb x (List.mem_cons_of_mem _ hx)) _
    · simp [secondCompleted,ite_eq_right g]

def cutExcess (b : List Nat) (p q : Nat) : Nat :=
  ((List.range (b.sum+1)).map (fun j=>
    if (prefMax b j,(cutAt b j).2.length)=(p,q)
    then firstCompleted b j-1 else 0)).sum

def cutCount (b : List Nat) (p q : Nat) : Nat := (rowCuts b).count (p,q)

theorem cutCount_as_sum (b : List Nat) (p q : Nat) :
    cutCount b p q =
      ((List.range (b.sum+1)).map (fun j=>if (prefMax b j,(cutAt b j).2.length)=(p,q) then 1 else 0)).sum := by
  rw [cutCount,rowCuts_offsets,List.count_eq_countP,List.countP_map]
  generalize List.range (b.sum+1)=L
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.countP_cons,List.map_cons,List.sum_cons,ih]
    simp only [Function.comp_apply,beq_iff_eq,Nat.add_comm]

theorem outerRows_count_defect (N : Nat) (b : List Nat) (v : PositiveBlocks b) (w : b.sum≤N)
    (p q : Nat) (hq : 0<q) (bound : p+q=N) :
    (outerRows b).count (p,q)=cutCount b p (q-1)+cutCount b (p+1) (q-1) := by
  rw [outerRows,List.count_flatMap,cutCount_as_sum,cutCount_as_sum,←sum_pointwise_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  let a := prefMax b j
  let r := (cutAt b j).2.length
  have jb : j≤b.sum := Nat.le_of_lt_succ (List.mem_range.mp hj)
  have ab : a+r≤N := Nat.le_trans (offset_bound b v j jb) w
  change (((List.range (a+1)).map (fun x=>(x,r+1))).count (p,q)) = _
  rw [List.count_eq_countP,List.countP_map]
  by_cases rh : r+1=q
  · have rr : r=q-1 := by omega
    have he : ((List.range (a+1)).countP (fun x=>(x,r+1)==(p,q)))=(List.range (a+1)).count p := by
      rw [List.count_eq_countP]
      apply List.countP_congr
      intro x _
      simp only [beq_iff_eq,Prod.mk.injEq,rh,and_true]
    change ((List.range (a+1)).countP (fun x=>(x,r+1)==(p,q))) =
      (if (a,r)=(p,q-1) then 1 else 0)+(if (a,r)=(p+1,q-1) then 1 else 0)
    rw [he,List.Nodup.count List.nodup_range]
    simp only [List.mem_range,Prod.mk.injEq,rr,and_true]
    by_cases ap : p≤a
    · rcases (show a=p ∨ a=p+1 from by omega) with e|e <;> (simp [e] <;> omega)
    · have hh : ¬p<a+1 := by omega
      have e1 : a≠p := by omega
      have e2 : a≠p+1 := by omega
      simp [hh,e1,e2]
  · have rr : r≠q-1 := by omega
    have he : ((List.range (a+1)).countP (fun x=>(x,r+1)==(p,q)))=0 := by
      rw [List.countP_eq_zero]
      intro j _
      simp [beq_iff_eq,Prod.mk.injEq,rh]
    change ((List.range (a+1)).countP (fun x=>(x,r+1)==(p,q))) =
      (if (a,r)=(p,q-1) then 1 else 0)+(if (a,r)=(p+1,q-1) then 1 else 0)
    rw [he]
    simp [Prod.mk.injEq,rr]

theorem innerRows_count_defect (N : Nat) (b : List Nat) (v : PositiveBlocks b) (w : b.sum≤N)
    (p q : Nat) (hp : 0<p) (bound : p+q=N) :
    (innerRows b).count (p,q)=cutCount b (p-1) q+cutCount b p q+cutExcess b (p-1) q := by
  rw [(innerRows_by_later b).count_eq,List.count_flatMap,cutCount_as_sum,cutCount_as_sum,cutExcess,
    ←sum_pointwise_add,←sum_pointwise_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  let a := prefMax b j
  let r := (cutAt b j).2.length
  have jb : j≤b.sum := Nat.le_of_lt_succ (List.mem_range.mp hj)
  have ab : a+r≤N := Nat.le_trans (offset_bound b v j jb) w
  have z : (((startRows b j).map (fun x=>(x+1,r))).count (p,q)) =
      if r=q then (startRows b j).count (p-1) else 0 := by
    rw [List.count_eq_countP,List.countP_map]
    by_cases e : r=q
    · rw [ite_eq_left e,List.count_eq_countP]
      apply List.countP_congr
      intro x _
      simp only [Function.comp_apply,beq_iff_eq,Prod.mk.injEq,e,and_true]
      omega
    · rw [ite_eq_right e,List.countP_eq_zero]
      intro x _
      simp [Function.comp_apply,beq_iff_eq,Prod.mk.injEq,e]
  change (((startRows b j).map (fun x=>(x+1,r))).count (p,q)) =
    (if (a,r)=(p-1,q) then 1 else 0)+(if (a,r)=(p,q) then 1 else 0)+
      (if (a,r)=(p-1,q) then firstCompleted b j-1 else 0)
  rw [z]
  by_cases e : r=q
  · rw [ite_eq_left e]
    simp only [Prod.mk.injEq,e,and_true]
    have ap : a≤p := by omega
    by_cases f : a=p
    · have t := secondCompleted_slack b v j jb
      have tt := secondCompleted_positive b v j
      have et : secondCompleted b j=1 := by change secondCompleted b j+a+r≤b.sum+1 at t; omega
      rw [show p-1=prefMax b j-1 by rw [←f],startRows_count_second b j jb (by dsimp [a] at f; omega),et]
      have g : prefMax b j=p := f
      simp [f,g,show ¬p=p-1 by omega]
    · by_cases g : a=p-1
      · have tt := firstCompleted_positive b v j
        rw [show p-1=prefMax b j from g.symm,startRows_count_max b j jb]
        have hne : prefMax b j≠p := f
        simp only [show a=prefMax b j from rfl,ite_true,hne,ite_false,Nat.add_zero]
        omega
      · have lt : a<p-1 := by omega
        have no : (startRows b j).count (p-1)=0 := by
          apply List.count_eq_zero.mpr
          intro h
          have ee := startRows_max b j jb _ h
          omega
        simp [f,g,no]
  · rw [ite_eq_right e]
    simp [Prod.mk.injEq,e]

theorem row_transfer_defect_one (N p q : Nat) (b : List Nat) (v : PositiveBlocks b) (w : b.sum≤N)
    (hp : 0<p) (hq : 0<q) (bound : p+q=N) :
    ((compositionChildren b).flatMap rowCuts).count (p,q) =
      cutCount b p (q-1)+cutCount b (p-1) q+
      cutCount b (p+1) (q-1)+cutCount b p q+cutExcess b (p-1) q := by
  rw [(rowCuts_child_pool b).count_eq,List.count_append,
    outerRows_count_defect N b v w p q hq bound,innerRows_count_defect N b v w p q hp bound]
  omega

end VincularFrontier
