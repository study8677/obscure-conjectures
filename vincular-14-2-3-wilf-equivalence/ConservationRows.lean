import CutConservation

namespace VincularFrontier

theorem rowCumulative_cons (a p q : Nat) (t : List Nat) :
    rowCumulative (a::t) p q =
      rowCumulative t (p-1) q + if q≤t.length+1 then a-p else 0 := by
  rw [rowCumulative_as_sum,rowCumulative_as_sum]
  change ((List.range (a+(t.sum+1))).map _).sum=_
  rw [List.range_add (n:=a) (m:=t.sum+1),List.map_append,List.sum_append,List.map_map]
  have pre : ((List.range a).map (fun j=>
      if p≤prefMax (a::t) j ∧ q≤(cutAt (a::t) j).2.length then 1 else 0)).sum =
        if q≤t.length+1 then a-p else 0 := by
    have hh : ((List.range a).map (fun j=>
      if p≤prefMax (a::t) j ∧ q≤(cutAt (a::t) j).2.length then 1 else 0))=
        (List.range a).map (fun j=>if p≤j ∧ q≤t.length+1 then 1 else 0) := by
      apply List.map_congr_left
      intro j hj
      have h := List.mem_range.mp hj
      simp [prefMax,cutAt,h,show ¬a≤j by omega]
    rw [hh]
    by_cases hm : q≤t.length+1
    · simp only [hm,and_true,ite_true]
      rw [(congrArg List.range (show a=min a p+(a-min a p) by omega)).trans (List.range_add (n:=min a p) (m:=a-min a p)),List.map_append,List.sum_append,List.map_map]
      have lo : ((List.range (min a p)).map (fun j=>if p≤j then 1 else 0))=(List.range (min a p)).map (fun _=>0) := by
        apply List.map_congr_left
        intro j hj
        have h := List.mem_range.mp hj
        simp [show ¬p≤j by omega]
      have hi : ((List.range (a-min a p)).map ((fun j=>if p≤j then 1 else 0) ∘ fun j=>min a p+j))=
          (List.range (a-min a p)).map (fun _=>1) := by
        apply List.map_congr_left
        intro j hj
        have h := List.mem_range.mp hj
        simp [show p≤min a p+j by omega]
      rw [lo,hi,sum_zero_map,Nat.zero_add]
      rw [show a-min a p=a-p by omega]
      generalize a-p=m
      induction m with
      | zero => rfl
      | succ m ih => rw [List.range_succ,List.map_append,List.sum_append,ih]; rfl
    · simp [hm,sum_zero_map]
  have post : ((List.range (t.sum+1)).map
      ((fun j=>if p≤prefMax (a::t) j ∧ q≤(cutAt (a::t) j).2.length then 1 else 0) ∘
         fun j=>a+j)) =
      (List.range (t.sum+1)).map (fun j=>if p-1≤prefMax t j ∧ q≤(cutAt t j).2.length then 1 else 0) := by
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply,prefMax,cutAt,show a≤a+j by omega,
      show ¬a+j<a by omega,ite_true,ite_false,show a+j-a=j by omega]
    have E : p≤1+prefMax t j ↔ p-1≤prefMax t j := by omega
    simp only [E]
  rw [pre,post,Nat.add_comm]

def rowMatrix (t : List Nat) (p q : Nat) := (rowCuts t).count (p,q)

theorem rowMatrix_as_sum (t : List Nat) (p q : Nat) :
    rowMatrix t p q=((List.range (t.sum+1)).map (fun j=>
          if prefMax t j=p ∧ (cutAt t j).2.length=q then 1 else 0)).sum := by
  rw [rowMatrix,rowCuts_offsets,List.count_eq_countP,List.countP_map]
  generalize List.range (t.sum+1)=L
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.countP_cons,List.map_cons,List.sum_cons,ih]
    simp [Function.comp_apply,Prod.mk.injEq,Nat.add_comm]

theorem generalExtra_cons (a r q : Nat) (t : List Nat) :
    generalExtra (a::t) r q = generalExtra t r q +
        if 0<r then (a-1)*rowMatrix t (r-1) q else 0 := by
  rw [generalExtra,generalExtra,rowMatrix_as_sum]
  change ((List.range (a+(t.sum+1))).map _).sum=_
  rw [List.range_add (n:=a) (m:=t.sum+1),List.map_append,List.sum_append,List.map_map]
  have pre : ((List.range a).map (fun j=>
      if (cutAt (a::t) j).2.length=q then (startRows (a::t) j).count r-1 else 0)).sum=0 := by
    have hh : ((List.range a).map (fun j=>
      if (cutAt (a::t) j).2.length=q then (startRows (a::t) j).count r-1 else 0))=
        (List.range a).map (fun _=>0) := by
      apply List.map_congr_left
      intro j hj
      have h := List.mem_range.mp hj
      rw [startRows_partial a t j h,List.count_reverse,List.Nodup.count List.nodup_range]
      split <;> first | rfl | split <;> rfl
    rw [hh,sum_zero_map]
  rw [pre,Nat.zero_add]
  have mult (a p q : Nat) (L : List Nat) :
      (a-1)*((L.map (fun j=>if prefMax t j=p ∧ (cutAt t j).2.length=q then 1 else 0)).sum)=
        (L.map (fun j=>if prefMax t j=p ∧ (cutAt t j).2.length=q then a-1 else 0)).sum := by
    induction L with
    | nil => simp
    | cons j L ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]
      split <;> simp
  rw [mult]
  generalize hL : List.range (t.sum+1)=L at *
  have lhs : (List.map
      ((fun j=>if (cutAt (a::t) j).2.length=q then (startRows (a::t) j).count r-1 else 0) ∘
         fun j=>a+j) L)=
     L.map (fun j=>
       (if (cutAt t j).2.length=q then (startRows t j).count r-1 else 0) +
       if 0<r ∧ prefMax t j=r-1 ∧ (cutAt t j).2.length=q then a-1 else 0) := by
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply,cutAt,show ¬a+j<a by omega,ite_false,show a+j-a=j by omega]
    rw [startRows_complete a t (a+j) (by omega),show a+j-a=j by omega,List.count_append]
    by_cases s : (cutAt t j).2.length=q
    · simp only [s,ite_true,and_true]
      by_cases e : r=1+prefMax t j
      · have J : j≤t.sum := by have g := List.mem_range.mp (hL ▸ hj); omega
        have nn : (startRows t j).count r=0 := by
          apply List.count_eq_zero.mpr
          intro h
          have z := startRows_max t j J r h
          omega
        rw [nn]
        simp [e,show 0<1+prefMax t j by omega]
      · have no : (List.replicate a (1+prefMax t j)).count r=0 := by
          apply List.count_eq_zero.mpr
          intro h
          exact e (List.mem_replicate.mp h).2
        simp only [no,Nat.zero_add]
        have k : ¬ (0<r ∧ prefMax t j=r-1) := by omega
        simp [k]
    · simp [s]
  rw [lhs,sum_pointwise_add]
  cases r <;> simp [sum_zero_map]


theorem prefMax_zero_iff (t : List Nat) (v : PositiveBlocks t) (j : Nat) (h : j≤t.sum) :
    prefMax t j=0 ↔ j=0 := by
  cases t with
  | nil => have z : j=0 := by simpa using h
           subst j
           simp [prefMax]
  | cons a t =>
    have a0 := v a List.mem_cons_self
    by_cases e : a≤j
    · simp [prefMax,e,show j≠0 by omega]
    · simp [prefMax,e]

theorem cutAt_zero_suffix (t : List Nat) (v : PositiveBlocks t) : (cutAt t 0).2=t := by
  cases t with
  | nil => rfl
  | cons a t => simp [cutAt,v a List.mem_cons_self]

theorem rowMatrix_zero (t : List Nat) (v : PositiveBlocks t) (q : Nat) :
    rowMatrix t 0 q=if q=t.length then 1 else 0 := by
  rw [rowMatrix_as_sum,List.range_succ_eq_map]
  simp only [List.map_cons,List.sum_cons,prefMax_zero_iff t v 0 (Nat.zero_le _),
    cutAt_zero_suffix t v,true_and,List.map_map]
  have w : ((List.range t.sum).map ((fun j=>if prefMax t j=0 ∧ (cutAt t j).2.length=q then 1 else 0) ∘
      Nat.succ)) = (List.range t.sum).map (fun _=>0) := by
    apply List.map_congr_left
    intro j hj
    have jh := List.mem_range.mp hj
    simp [Function.comp_apply,prefMax_zero_iff t v (j+1) (by omega)]
  rw [w,sum_zero_map,Nat.add_zero]
  simp [eq_comm]

theorem row_conservation_at_two (b : List Nat) (v : PositiveBlocks b) (q : Nat) (h : 0<q) :
    rowCumulative b 1 (q+1) = generalExtra b 1 q + rowCumulative b 0 (q+2) := by
  induction b with
  | nil =>
    simp [rowCumulative_as_sum,generalExtra,show List.range 1=[0] from rfl,cutAt,startRows,prefMax]
  | cons a t ih =>
    have vt : PositiveBlocks t := fun x hx=>v x (List.mem_cons_of_mem _ hx)
    rw [rowCumulative_cons,rowCumulative_cons,generalExtra_cons]
    simp only [Nat.sub_self,Nat.zero_sub,Nat.sub_zero,Nat.zero_lt_succ,ite_true,rowMatrix_zero t vt]
    have diff (t : List Nat) (q : Nat) :
        rowCumulative t 0 (q+1) = rowCumulative t 0 (q+2) +
          if q+1≤t.length then (t.getD (t.length-(q+1)) 0) else 0 := by
      induction t with
      | nil => simp [rowCumulative_as_sum,show List.range 1=[0] from rfl,cutAt]
      | cons c s ihs =>
        rw [rowCumulative_cons,rowCumulative_cons]
        simp only [Nat.zero_sub,Nat.sub_zero,List.length_cons]
        by_cases eq : q=s.length
        · have e : s.length+1-(q+1)=0 := by omega
          have z : rowCumulative s 0 (q+1)=rowCumulative s 0 (q+2) := by
            simpa [show ¬q+1≤s.length by omega] using ihs
          simpa [eq] using z
        · by_cases lt : q<s.length
          · have e : s.length+1-(q+1)=(s.length-(q+1))+1 := by omega
            simp only [show q+1≤s.length+1 by omega,show q+2≤s.length+1 by omega,ite_true,
              e,List.getD_cons_succ]
            rw [ihs,ite_eq_left (show q+1≤s.length by omega)]
            omega
          · simp [show ¬q+1≤s.length+1 by omega,show ¬q+2≤s.length+1 by omega,ihs,
              show ¬q+1≤s.length by omega]
    have ex (t : List Nat) (v : PositiveBlocks t) :
        generalExtra t 1 q = if q+1≤t.length then t.getD (t.length-(q+1)) 0-1 else 0 := by
      induction t with
      | nil => simp [generalExtra,show List.range 1=[0] from rfl,cutAt,startRows,prefMax]
      | cons c s ihs =>
        have vs : PositiveBlocks s := fun x hx=>v x (List.mem_cons_of_mem _ hx)
        rw [generalExtra_cons,ihs vs,rowMatrix_zero s vs]
        simp only [Nat.lt_add_one,ite_true,List.length_cons]
        by_cases eq : q=s.length
        · have e : s.length+1-(q+1)=0 := by omega
          simp [eq,show ¬s.length+1≤s.length by omega]
        · by_cases lt : q<s.length
          · have e : s.length+1-(q+1)=(s.length-(q+1))+1 := by omega
            simp [e,eq,show q+1≤s.length by omega,show q+1≤s.length+1 by omega]
          · simp [eq,show ¬q+1≤s.length by omega,show ¬q+1≤s.length+1 by omega]
    rw [diff,ex t vt]
    by_cases eq : q=t.length
    · simp [eq,show ¬t.length+1≤t.length by omega,Nat.add_comm]
    · by_cases lt : q<t.length
      · have oo := v a List.mem_cons_self
        simp [eq,show q+1≤t.length by omega,show q≤t.length by omega,show q+2≤t.length+1 by omega,List.getD_eq_getElem?_getD]
        have ix : t.length-(q+1)<t.length := by omega
        have mem : t.getD (t.length-(q+1)) 0 ∈ t := by
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ix]
          exact List.getElem_mem _
        have pos := vt _ mem
        rw [List.getD_eq_getElem?_getD] at pos
        omega
      · simp [eq,show ¬q+1≤t.length by omega,show ¬q≤t.length by omega,show ¬q+2≤t.length+1 by omega]


theorem generalExtra_zero (b : List Nat) (q : Nat) : generalExtra b 0 q=0 := by
  induction b with
  | nil => simp [generalExtra,show List.range 1=[0] from rfl,startRows,cutAt,prefMax]
  | cons a t ih => simp [generalExtra_cons,ih]

theorem seed_conservation_first_two (k n p q : Nat) (hp : 0<p) (hp' : p≤2) (hq : 0<q) :
    seedCumulative k n (p-1) (q+1) =
      seedExtra k n (p-1) q + seedCumulative k n 0 (p+q) := by
  by_cases e : p=1
  · subst p
    unfold seedExtra
    have H : ((seedDesc k n).map (fun b=>generalExtra b (1-1) q)).sum=0 := by
      have L : (seedDesc k n).map (fun b=>generalExtra b (1-1) q) =
          (seedDesc k n).map (fun _=>0) := by
        apply List.map_congr_left
        intros
        apply generalExtra_zero
      rw [L,sum_zero_map]
    rw [H,Nat.zero_add,Nat.add_comm q 1]
  · have P : p=2 := by omega
    subst p
    rw [seedCumulative_sum,seedCumulative_sum,seedExtra,←sum_pointwise_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    rw [Nat.add_comm 2 q]
    exact row_conservation_at_two b (seedDesc_valid _ _ _ hb).1 q hq

end VincularFrontier
