import NoLossWeights

namespace VincularFrontier

def cutAt : List Nat → Nat → Nat × List Nat
  | [],_ => (0,[])
  | b::bs,k => if k<b then (k,(b-k)::bs)
      else let p:=cutAt bs (k-b); (p.1+1,p.2)

theorem cutAt_mass (b : List Nat) (k : Nat) (h : k≤b.sum) :
    (cutAt b k).2.sum=b.sum-k := by
  induction b generalizing k with
  | nil => simp [cutAt]
  | cons a t ih =>
    unfold cutAt
    by_cases hk : k<a
    · rw [ite_eq_left hk]
      change a-k+t.sum=a+t.sum-k
      omega
    · rw [ite_eq_right hk]
      have kt : k-a≤t.sum := by change k≤a+t.sum at h; omega
      change (cutAt t (k-a)).2.sum=a+t.sum-k
      rw [ih _ kt]
      omega

theorem cutAt_additional (b : List Nat) (x y : Nat)
    (hy : x+y≤b.sum) :
    (cutAt (cutAt b x).2 y).2=(cutAt b (x+y)).2 := by
  induction b generalizing x y with
  | nil => rfl
  | cons a t ih =>
    change x+y≤a+t.sum at hy
    by_cases bx : x<a
    · rw [cutAt,ite_eq_left bx]
      change (cutAt ((a-x)::t) y).2=(cutAt (a::t) (x+y)).2
      by_cases h : x+y<a
      · rw [cutAt,ite_eq_left (show y<a-x by omega),cutAt,ite_eq_left h]
        have p : a-x-y=a-(x+y) := by omega
        rw [p]
      · rw [cutAt,ite_eq_right (show ¬y<a-x by omega),cutAt,ite_eq_right h]
        have p : y-(a-x)=x+y-a := by omega
        rw [p]
    · rw [cutAt,ite_eq_right bx]
      change (cutAt (cutAt t (x-a)).2 y).2=(cutAt (a::t) (x+y)).2
      rw [cutAt,ite_eq_right (show ¬x+y<a by omega)]
      rw [ih (x-a) y (by omega),show x-a+y=x+y-a by omega]

theorem cuts_by_offsets (i : Nat) (b : List Nat) :
    retainedCutsAux i b = (List.range (b.sum+1)).map (fun k=>(i+(cutAt b k).1,(cutAt b k).2)) := by
  induction b generalizing i with
  | nil => simp [retainedCutsAux,cutAt]
  | cons a t ih =>
    rw [retainedCutsAux,ih (i+1)]
    change _=((List.range (a+(t.sum+1))).map (fun k=>(i+(cutAt (a::t) k).1,(cutAt (a::t) k).2)))
    rw [List.range_add (n:=a) (m:=t.sum+1),List.map_append,List.map_map]
    congr 1
    · apply List.map_congr_left
      intro k hk
      have q := List.mem_range.mp hk
      simp only [cutAt,ite_eq_left q]
    · apply List.map_congr_left
      intro k hk
      have e : ¬a+k<a := by omega
      simp only [Function.comp_apply,cutAt,ite_eq_right e,show a+k-a=k by omega]
      have vv : (i+1)+ (cutAt t k).1=i+((cutAt t k).1+1) := by omega
      rw [vv]

theorem cutAt_first (b : List Nat) (k : Nat) :
    (cutAt b k).1=prefMax b k := by
  induction b generalizing k with
  | nil => rfl
  | cons a t ih =>
    by_cases h : k<a
    · rw [cutAt,prefMax,ite_eq_left h,ite_eq_right (show ¬a≤k by omega)]
    · rw [cutAt,prefMax,ite_eq_right h,ite_eq_left (show a≤k by omega)]
      change (cutAt t (k-a)).1+1=1+prefMax t (k-a)
      rw [ih,Nat.add_comm]


def startRows (b : List Nat) (k : Nat) : List Nat :=
  (List.range (k+1)).map (fun j=>prefMax (cutAt b j).2 (k-j))

theorem list_range_sub_reflect (k : Nat) :
    ((List.range (k+1)).map (fun j=>k-j))=(List.range (k+1)).reverse := by
  have h := (List.reverse_range' (s:=0) (n:=k+1))
  have hh : 0+(k+1)-1=k := by omega
  simpa only [←List.range_eq_range',hh] using h.symm

theorem startRows_partial (a : Nat) (t : List Nat) (k : Nat) (h : k<a) :
    startRows (a::t) k=(List.range (k+1)).reverse := by
  rw [startRows,←list_range_sub_reflect]
  apply List.map_congr_left
  intro j hj
  have ha := List.mem_range.mp hj
  simp only [cutAt,ite_eq_left (show j<a by omega)]
  rw [prefMax,ite_eq_right (show ¬a-j≤k-j by omega)]

theorem startRows_complete (a : Nat) (t : List Nat) (k : Nat) (h : a≤k) :
    startRows (a::t) k=
      List.replicate a (1+prefMax t (k-a))++startRows t (k-a) := by
  rw [startRows,show k+1=a+(k-a+1) by omega,List.range_add (n:=a) (m:=k-a+1),List.map_append,List.map_map]
  congr 1
  · have g : ((List.range a).map (fun _=>1+prefMax t (k-a)))=
        List.replicate a (1+prefMax t (k-a)) := by
      change ((List.range a).map (Function.const Nat (1+prefMax t (k-a))))=_
      rw [List.map_const,List.length_range]
    rw [←g]
    apply List.map_congr_left
    intro j hj
    have ja := List.mem_range.mp hj
    simp only [cutAt,ite_eq_left ja]
    rw [prefMax,ite_eq_left (show a-j≤k-j by omega),show k-j-(a-j)=k-a by omega]
  · unfold startRows
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply,cutAt,ite_eq_right (show ¬a+j<a by omega),
      show a+j-a=j by omega,show k-(a+j)=k-a-j by omega]

theorem startRows_max (b : List Nat) (k : Nat) (h : k≤b.sum) :
    ∀ r∈startRows b k, r≤prefMax b k := by
  induction b generalizing k with
  | nil =>
    have hk : k=0 := by simpa using h
    subst k
    intro r hr
    have eq : r=0 := List.mem_singleton.mp hr
    simp [eq,prefMax]
  | cons a t ih =>
    intro r hr
    by_cases e : k<a
    · rw [startRows_partial a t k e,List.mem_reverse] at hr
      rw [prefMax,ite_eq_right (show ¬a≤k by omega)]
      have lt := List.mem_range.mp hr
      omega
    · have ha : a≤k := by omega
      rw [startRows_complete a t k ha,List.mem_append] at hr
      rw [prefMax,ite_eq_left ha]
      rcases hr with hr|hr
      · rw [(List.mem_replicate.mp hr).2]
        exact Nat.le_refl _
      · have hk : k-a≤t.sum := by change k≤a+t.sum at h; omega
        have ht := ih (k-a) hk r hr
        omega

def firstCompleted (b : List Nat) (k : Nat) : Nat :=
  match b with
  | [] => 1
  | a::_ => if a≤k then a else 1

def secondCompleted (b : List Nat) (k : Nat) : Nat :=
  match b with
  | [] => 1
  | a::t => if a≤k then firstCompleted t (k-a) else 1

theorem startRows_count_max (b : List Nat) (k : Nat) (h : k≤b.sum) :
    (startRows b k).count (prefMax b k)=firstCompleted b k := by
  cases b with
  | nil =>
    have hk : k=0 := by simpa using h
    subst k
    rfl
  | cons a t =>
    by_cases e : k<a
    · rw [startRows_partial a t k e,List.count_reverse,prefMax,ite_eq_right (show ¬a≤k by omega)]
      rw [List.Nodup.count List.nodup_range]
      simp [firstCompleted,show ¬a≤k by omega]
    · have ha : a≤k := by omega
      rw [startRows_complete a t k ha,List.count_append,prefMax,ite_eq_left ha]
      have n : (startRows t (k-a)).count (1+prefMax t (k-a))=0 := by
        apply List.count_eq_zero.mpr
        intro hm
        have ht : k-a≤t.sum := by change k≤a+t.sum at h; omega
        have e := startRows_max t (k-a) ht _ hm
        omega
      rw [n]
      simp [firstCompleted,ha]

theorem startRows_count_second (b : List Nat) (k : Nat) (h : k≤b.sum)
    (p : 0<prefMax b k) :
    (startRows b k).count (prefMax b k-1)=secondCompleted b k := by
  cases b with
  | nil => simp [prefMax] at p
  | cons a t =>
    by_cases e : k<a
    · rw [startRows_partial a t k e,List.count_reverse,prefMax,ite_eq_right (show ¬a≤k by omega)]
      rw [List.Nodup.count List.nodup_range]
      have w : k-1∈List.range (k+1) := List.mem_range.mpr (by omega)
      simp [secondCompleted,show ¬a≤k by omega,w]
    · have ha : a≤k := by omega
      rw [startRows_complete a t k ha,List.count_append,prefMax,ite_eq_left ha,
        show 1+prefMax t (k-a)-1=prefMax t (k-a) by omega]
      have ne : 1+prefMax t (k-a)≠prefMax t (k-a) := by omega
      have nr : (List.replicate a (1+prefMax t (k-a))).count (prefMax t (k-a))=0 := by
        apply List.count_eq_zero.mpr
        intro hm
        have e := (List.mem_replicate.mp hm).2
        omega
      rw [nr,Nat.zero_add,startRows_count_max t (k-a) (by change k≤a+t.sum at h; omega)]
      simp [secondCompleted,ha]

end VincularFrontier
