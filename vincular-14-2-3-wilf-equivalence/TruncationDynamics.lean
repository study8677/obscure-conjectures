import ProjectedGrowth

namespace VincularFrontier

def trimEnd (t : Nat) (b : List Nat) := truncatePrefix b (b.sum-t)

theorem sum_le_retained (i : Nat) (b : List Nat) (a : Nat × List Nat)
    (h : a∈retainedCutsAux i b) : a.2.sum≤b.sum := by
  induction b generalizing i a with
  | nil =>
    simp only [retainedCutsAux,List.mem_singleton] at h
    subst a; exact Nat.le_refl _
  | cons x b ih =>
    simp only [retainedCutsAux,List.mem_append] at h
    rcases h with he|he
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
      change x-d+b.sum≤x+b.sum
      omega
    · have q := ih (i+1) a he
      change a.2.sum≤x+b.sum
      omega

theorem cut_repeat_ones (i k : Nat) :
    retainedCutsAux i (List.replicate k 1) =
      (List.range (k+1)).map (fun d=>(i+d,List.replicate (k-d) 1)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,retainedCutsAux,ih (i+1),List.range_succ_eq_map (n:=k+1),List.map_cons,List.map_map]
    simp only [show List.range 1=[0] from rfl,List.map_cons,List.map_nil,List.singleton_append,Nat.add_zero,Nat.sub_zero]
    change (i,1::List.replicate k 1)::
      ((List.range (k+1)).map (fun d=>(i+1+d,List.replicate (k-d) 1)))=
      (i,1::List.replicate k 1)::
      ((List.range (k+1)).map (fun d=>(i+(d+1),List.replicate (k+1-(d+1)) 1)))
    congr 1
    apply List.map_congr_left
    intro d _
    have e : k+1-(d+1)=k-d := by omega
    rw [e,show i+1+d=i+(d+1) by omega]

theorem filter_range_initial (r k : Nat) (kr : k≤r) :
    ((List.range r).filter (fun d=>decide (d<k)))=List.range k := by
  rw [show r=k+(r-k) by omega,List.range_add,List.filter_append]
  have hh : ((List.range k).filter (fun d=>decide (d<k)))=List.range k :=
    List.filter_eq_self.mpr (fun d h=>decide_eq_true (List.mem_range.mp h))
  have ht : (((List.range (r-k)).map (k+·)).filter (fun d=>decide (d<k)))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro d hd
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
    simp only [decide_eq_true_eq]
    omega
  rw [hh,ht,List.append_nil]

theorem trim_retained (i : Nat) (b : List Nat) (z : Nat) (hz : z≤b.sum) :
    retainedCutsAux i (trimEnd z b) =
      ((retainedCutsAux i b).filter (fun p=>decide (z≤p.2.sum))).map
        (fun p=>(p.1,trimEnd z p.2)) := by
  induction b generalizing i with
  | nil =>
    have e : z=0 := by simpa using hz
    subst z
    rfl
  | cons a t ih =>
    rw [retainedCutsAux,List.filter_append,List.map_append,List.filter_map,List.map_map]
    by_cases he : z≤t.sum
    · have h1 : a≤(a::t).sum-z := by change a≤a+t.sum-z; omega
      have e1 : (a::t).sum-z-a=t.sum-z := by change a+t.sum-z-a=t.sum-z; omega
      have eTr : trimEnd z (a::t) = a::trimEnd z t := by
        unfold trimEnd
        rw [truncatePrefix,ite_eq_left h1,e1]
      rw [eTr,retainedCutsAux,ih (i+1) he]
      congr 1
      have full : (List.range a |>.filter ((fun p : Nat × List Nat=>decide (z≤p.2.sum)) ∘
          (fun d=>(i+d,(a-d)::t))))=List.range a := by
        apply List.filter_eq_self.mpr
        intro d hd
        apply decide_eq_true
        change z≤a-d+t.sum
        omega
      rw [full]
      apply List.map_congr_left
      intro d hd
      have ht : a-d≤((a-d)::t).sum-z := by change a-d≤a-d+t.sum-z; omega
      have ee : ((a-d)::t).sum-z-(a-d)=t.sum-z := by change a-d+t.sum-z-(a-d)=t.sum-z; omega
      change (i+d,(a-d)::trimEnd z t)=(i+d,trimEnd z ((a-d)::t))
      unfold trimEnd
      rw [truncatePrefix,ite_eq_left ht,ee]
    · let k := a+t.sum-z
      have ka : k<a := by dsimp [k]; change z≤a+t.sum at hz; omega
      have et : trimEnd z (a::t)=List.replicate k 1 := by
        unfold trimEnd
        change truncatePrefix (a::t) k=_
        rw [truncatePrefix,ite_eq_right (show ¬a≤k by omega)]
      rw [et,cut_repeat_ones]
      have er : ((retainedCutsAux (i+1) t).filter (fun p=>decide (z≤p.2.sum)))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro p hp
        have e := sum_le_retained _ _ _ hp
        simp only [decide_eq_true_eq]
        omega
      rw [er,List.map_nil,List.append_nil]
      have eL : (List.range a |>.filter ((fun p : Nat × List Nat=>decide (z≤p.2.sum)) ∘
          (fun d=>(i+d,(a-d)::t))))=List.range (k+1) := by
        rw [←filter_range_initial a (k+1) (by omega)]
        apply List.filter_congr
        intro d hd
        have b := List.mem_range.mp hd
        apply Bool.eq_iff_iff.mpr
        change decide (z≤a-d+t.sum)=true ↔ decide (d<k+1)=true
        simp only [decide_eq_true_eq]
        dsimp [k]
        change z≤a+t.sum at hz
        omega
      rw [eL]
      apply List.map_congr_left
      intro d hd
      have dh := List.mem_range.mp hd
      have eS : ((a-d)::t).sum-z=k-d := by
        change a-d+t.sum-z=k-d
        dsimp [k]
        omega
      change (i+d,List.replicate (k-d) 1)=(i+d,trimEnd z ((a-d)::t))
      unfold trimEnd
      rw [eS,truncatePrefix,ite_eq_right (show ¬a-d≤k-d by omega)]

def truncatePool (z : Nat) (B : List (List Nat)) : List (List Nat) :=
  (B.filter (fun b=>decide (z≤b.sum))).map (trimEnd z)

def cutImage (i z : Nat) (b : List Nat) : List (List Nat) :=
  ((retainedCutsAux i b).filter (fun p=>decide (z≤p.2.sum))).map
    (fun p=>(p.1+1)::trimEnd z p.2)

def newSingletons (i z : Nat) (b : List Nat) : List (List Nat) :=
  ((retainedCutsAux i b).filter (fun p=>decide (p.2.sum<z ∧ z≤p.1+1+p.2.sum))).map
    (fun p=>List.replicate (p.1+1+p.2.sum-z) 1)

theorem filter_split_then_map {α β : Type} (L : List α)
    (good first : α→Bool) (f g h : α→β)
    (E : ∀ x∈L, good x=true → f x=if first x then g x else h x)
    (I : ∀ x∈L, first x=true → good x=true) :
    ((L.filter good).map f).Perm
      (((L.filter first).map g)++((L.filter (fun x=>good x && !(first x))).map h)) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    have tt := ih (fun x hx=>E x (by simp [hx])) (fun x hx=>I x (by simp [hx]))
    by_cases fa : first a=true
    · have ga := I a (by simp) fa
      have eh := E a (by simp) ga
      simp only [fa,ite_true] at eh
      simpa [List.filter_cons,fa,ga,eh] using tt.cons (g a)
    · have fb : first a=false := Bool.eq_false_iff.mpr fa
      by_cases ga : good a=true
      · have eh := E a (by simp) ga
        simp only [fb,Bool.false_eq_true,ite_false] at eh
        have hop := List.perm_middle (a:=h a) (l₁:=(List.filter first t).map g)
          (l₂:=(List.filter (fun x=>good x && !(first x)) t).map h)
        simpa [List.filter_cons,fb,ga,eh] using (tt.cons (h a)).trans hop.symm
      · have gb : good a=false := Bool.eq_false_iff.mpr ga
        simpa [List.filter_cons,fb,gb] using tt

theorem truncate_child_decomposition (z : Nat) (b : List Nat) :
    (truncatePool z (compositionChildren b)).Perm (cutImage 0 z b ++ newSingletons 0 z b) := by
  unfold truncatePool cutImage newSingletons compositionChildren
  rw [shiftedChildren 0 b,List.filter_map,List.map_map]
  change (((retainedCutsAux 0 b).filter (fun p=>decide (z≤p.1+1+p.2.sum))).map
      (fun p=>trimEnd z ((p.1+1)::p.2))).Perm _
  have eq : ((retainedCutsAux 0 b).filter
      (fun p=>decide (z≤p.1+1+p.2.sum) && !decide (z≤p.2.sum))) =
      ((retainedCutsAux 0 b).filter
      (fun p=>decide (p.2.sum<z ∧ z≤p.1+1+p.2.sum))) := by
    apply List.filter_congr
    intro p _
    by_cases b : z≤p.2.sum
    · have nc : ¬p.2.sum<z := by omega
      simp [b,nc]
    · have nc : p.2.sum<z := by omega
      simp [b,nc]
  rw [←eq]
  apply filter_split_then_map
  · intro ⟨a,s⟩ _ hg
    simp only [decide_eq_true_eq,trimEnd,List.sum_cons]
    rw [truncatePrefix]
    by_cases h : z≤s.sum
    · have es : a+1≤a+1+s.sum-z := by omega
      have e : a+1+s.sum-z-(a+1)=s.sum-z := by omega
      change (if a+1≤a+1+s.sum-z then _ else _)=(if z≤s.sum then _ else _)
      rw [ite_eq_left es,ite_eq_left h,e]
    · have es : ¬a+1≤a+1+s.sum-z := by
        have g : z≤a+1+s.sum := of_decide_eq_true hg
        omega
      change (if a+1≤a+1+s.sum-z then _ else _)=(if z≤s.sum then _ else _)
      rw [ite_eq_right es,ite_eq_right h]
  · intro ⟨a,s⟩ _ hg
    have g : z≤s.sum := of_decide_eq_true hg
    exact decide_eq_true (by change z≤a+1+s.sum; omega)

theorem cutImage_eq_children (b : List Nat) (z : Nat) :
    cutImage 0 z b=if z≤b.sum then compositionChildren (trimEnd z b) else [] := by
  by_cases hz : z≤b.sum
  · rw [ite_eq_left hz,compositionChildren,shiftedChildren 0,trim_retained 0 b z hz]
    rw [cutImage,List.map_map]
    rfl
  · rw [ite_eq_right hz,cutImage]
    have er : ((retainedCutsAux 0 b).filter (fun p=>decide (z≤p.2.sum)))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      have e := sum_le_retained _ _ _ hp
      simp only [decide_eq_true_eq]
      omega
    rw [er,List.map_nil]


theorem flatMap_blocks {A C : Type} (L : List A) (f g : A→List C) :
    (L.flatMap (fun a=>f a++g a)).Perm (L.flatMap f ++ L.flatMap g) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    apply ((ih.append_left (f a++g a)).trans _)
    simp only [List.append_assoc]
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁:=g a) (l₂:=t.flatMap f)).append_right (t.flatMap g)).append_left (f a)

theorem flatMap_perm_each {A C : Type} (L : List A) (f g : A→List C)
    (H : ∀ a∈L, (f a).Perm (g a)) : (L.flatMap f).Perm (L.flatMap g) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    exact (H a (by simp)).append (ih (fun x hx=>H x (by simp [hx])))

theorem flatMap_filtered {A C : Type} (L : List A) (guard : A→Bool) (f : A→List C) :
    (L.filter guard).flatMap f = L.flatMap (fun a=>if guard a then f a else []) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    by_cases h : guard a=true
    · simp [h,ih]
    · have e := Bool.eq_false_iff.mpr h
      simp [e,ih]
theorem trim_children_pool (z : Nat) (U : List (List Nat)) :
    (truncatePool z (U.flatMap compositionChildren)).Perm
      (((truncatePool z U).flatMap compositionChildren)++(U.flatMap (newSingletons 0 z))) := by
  have left : truncatePool z (U.flatMap compositionChildren)=
      U.flatMap (fun b=>truncatePool z (compositionChildren b)) := by
    simp only [truncatePool,List.filter_flatMap,List.map_flatMap]
  rw [left]
  apply (flatMap_perm_each _ _ _ (fun b _=>truncate_child_decomposition z b)).trans
  apply (flatMap_blocks U (cutImage 0 z) (newSingletons 0 z)).trans
  have right : (U.flatMap (cutImage 0 z))=((truncatePool z U).flatMap compositionChildren) := by
    unfold truncatePool
    rw [List.flatMap_map,flatMap_filtered]
    apply flatMap_congr_on
    intro b _
    rw [cutImage_eq_children b z]
    by_cases h : z≤b.sum
    · rw [ite_eq_left h,ite_eq_left (decide_eq_true h)]
    · rw [ite_eq_right h,ite_eq_right (fun e=>h (of_decide_eq_true e))]
  rw [right]

theorem len_trunc (b : List Nat) (k : Nat) :
    (truncatePrefix b k).length=prefMax b k := by
  induction b generalizing k with
  | nil => rfl
  | cons a b ih =>
    rw [truncatePrefix,prefMax]
    by_cases h : a≤k
    · rw [ite_eq_left h,ite_eq_left h,List.length_cons,ih,Nat.add_comm]
    · rw [ite_eq_right h,ite_eq_right h,List.length_replicate]

def wholeCuts (B : List (List Nat)) : List (Nat × Nat) :=
  B.flatMap (fun b=>(retainedCuts b).map (fun p=>(p.1,p.2.length)))

theorem jointCuts_is_whole_of_trim (z : Nat) (U : List (List Nat)) :
    wholeCuts (truncatePool z U)=jointCuts z U := by
  unfold wholeCuts truncatePool jointCuts
  rw [List.flatMap_map,flatMap_filtered]
  apply flatMap_congr_on
  intro b _
  by_cases h : z≤b.sum
  · rw [ite_eq_left (decide_eq_true h)]
    unfold retainedCuts
    rw [trim_retained 0 b z h,List.map_map]
    apply List.map_congr_left
    rintro ⟨r,s⟩ _
    simp only [Function.comp_apply,trimEnd,len_trunc]
  · rw [ite_eq_right (fun e=>h (of_decide_eq_true e))]
    have no : ((retainedCuts b).filter (fun p=>decide (z≤p.2.sum)))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      have e := sum_le_retained _ _ _ hp
      simp only [decide_eq_true_eq]
      omega
    rw [no,List.map_nil]

def seedDesc : Nat → Nat → List (List Nat)
  | k,0 => [List.replicate k 1]
  | k,n+1 => (seedDesc k n).flatMap compositionChildren

def seedPool (ks : List (Nat × Nat)) : List (List Nat) :=
  ks.flatMap (fun (k,n)=>seedDesc k n)

def seedLengths (i z : Nat) (b : List Nat) : List Nat :=
  ((retainedCutsAux i b).filter (fun p=>decide (p.2.sum<z ∧ z≤p.1+1+p.2.sum))).map
    (fun p=>p.1+1+p.2.sum-z)

theorem singleton_births_eq (z : Nat) (B : List (List Nat)) :
    (B.flatMap (newSingletons 0 z)) =
      seedPool ((B.flatMap (seedLengths 0 z)).map (fun k=>(k,0))) := by
  unfold seedPool
  rw [List.flatMap_map,List.flatMap_assoc]
  apply flatMap_congr_on
  intro b _
  unfold seedLengths newSingletons
  rw [List.flatMap_map]
  let S := ((retainedCutsAux 0 b).filter (fun p=>decide (p.2.sum<z ∧ z≤p.1+1+p.2.sum)))
  change S.map (fun p=>List.replicate (p.1+1+p.2.sum-z) 1) =
    S.flatMap (fun p=>[List.replicate (p.1+1+p.2.sum-z) 1])
  exact List.map_eq_flatMap

theorem seedPool_step (ks : List (Nat × Nat)) :
    ((seedPool ks).flatMap compositionChildren)=
      seedPool (ks.map (fun p=>(p.1,p.2+1))) := by
  unfold seedPool
  rw [List.flatMap_assoc,List.flatMap_map]
  rfl

theorem truncate_compositions_is_seedPool (n z : Nat) :
    ∃ ks : List (Nat × Nat), (truncatePool z (compositions n)).Perm (seedPool ks) := by
  induction n with
  | zero =>
    by_cases h : z=0
    · subst z
      exact ⟨[(0,0)],List.Perm.refl _⟩
    · refine ⟨[],?_⟩
      have e : ¬z≤0 := by omega
      simp [seedPool,compositions,truncatePool,e]
  | succ n ih =>
    obtain ⟨ks,he⟩ := ih
    let new := ((compositions n).flatMap (seedLengths 0 z)).map (fun k=>(k,0))
    refine ⟨ks.map (fun p=>(p.1,p.2+1))++new,?_⟩
    unfold compositions
    apply (trim_children_pool z (compositions n)).trans
    rw [singleton_births_eq]
    change List.Perm _ (seedPool (_++new))
    have ea : seedPool (ks.map (fun p=>(p.1,p.2+1))++new) =
        seedPool (ks.map (fun p=>(p.1,p.2+1)))++seedPool new := by simp only [seedPool,List.flatMap_append]
    rw [ea,←seedPool_step]
    exact (he.flatMap_right _).append_right _

theorem whole_seedPool_symm (ks : List (Nat × Nat))
    (H : ∀ k n, (wholeCuts (seedDesc k n)).Perm ((wholeCuts (seedDesc k n)).map Prod.swap)) :
    (wholeCuts (seedPool ks)).Perm ((wholeCuts (seedPool ks)).map Prod.swap) := by
  unfold wholeCuts seedPool
  rw [List.flatMap_assoc,List.map_flatMap]
  apply flatMap_perm_each
  rintro ⟨a,b⟩ _
  exact H a b

/-- For the full open step it suffices to prove cut symmetry for unrestricted
descendants of every pure decreasing seed. No additional truncation parameter
or initial-weight condition is needed. -/
theorem counts_if_decreasing_seed_symmetry
    (H : ∀ k n, (wholeCuts (seedDesc k n)).Perm ((wholeCuts (seedDesc k n)).map Prod.swap))
    (n : Nat) : (aGeneration n).length=(compositions n).length := by
  apply counts_if_joint_symmetry _ n
  intro N t
  cases N with
  | zero =>
    by_cases h : t=0
    · subst t
      exact List.Perm.refl _
    · have e : ¬t≤0 := by omega
      simp [jointAfter,compositions,eligible,e]
  | succ N =>
    unfold compositions
    apply joint_after_symmetric_of_cuts
    rw [←jointCuts_is_whole_of_trim]
    obtain ⟨ks,p⟩ := truncate_compositions_is_seedPool N t
    have pp := p.flatMap_right (fun b=>(retainedCuts b).map (fun x=>(x.1,x.2.length)))
    exact pp.trans ((whole_seedPool_symm ks H).trans (pp.symm.map Prod.swap))

end VincularFrontier
