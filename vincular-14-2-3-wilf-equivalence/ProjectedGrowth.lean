import CutSymmetry

namespace VincularFrontier

def project (b : List Nat) : Nat × Nat := (b.headD 0,b.sum-b.headD 0)
def leftRows (p : Nat × Nat) : List (Nat × Nat) :=
  (List.range p.1).map (fun j=>(j+1,p.1+p.2-j))
def rightRowsA (p : Nat × Nat) : List (Nat × Nat) :=
  (List.range (p.2+1)).map (fun s=>(p.1+1,s))
def aChildren (p : Nat × Nat) := leftRows p ++ rightRowsA p
def aGeneration : Nat → List (Nat × Nat)
  | 0 => [(0,0)]
  | n+1 => (aGeneration n).flatMap aChildren

def leftRowsB (b : List Nat) := leftRows (project b)
def rightRowsB : List Nat → List (Nat × Nat)
  | [] => [(1,0)]
  | _::t => (retainedCutsAux 1 t).map (fun (i,s)=>(i+1,s.sum))

theorem project_children (b : List Nat) :
    (compositionChildren b).map project=leftRowsB b++rightRowsB b := by
  cases b with
  | nil => rfl
  | cons r t =>
    unfold compositionChildren
    simp only [compositionChildrenAux,List.map_append,List.map_map,leftRowsB,rightRowsB]
    rw [shiftedChildren 1 t,List.map_map]
    congr 1
    · unfold leftRows project
      simp only [List.headD_cons,List.sum_cons]
      apply List.map_congr_left
      intro j hj
      have hr := List.mem_range.mp hj
      change (1+j,(1+j+(r-j+t.sum))-(1+j))=(j+1,r+(r+t.sum-r)-j)
      have e : r+t.sum-r=t.sum := by omega
      rw [e]
      congr 1 <;> omega
    · apply List.map_congr_left
      intro ⟨a,s⟩ h
      change (a+1,(a+1+s.sum)-(a+1))=(a+1,s.sum)
      congr 1
      omega

def exactT (s : Nat) (P : List (Nat × Nat)) : List Nat :=
  (P.filter (fun p=>decide (p.2=s))).map Prod.fst

theorem filtered_range_single (n x : Nat) (h : x<n) :
    ((List.range n).filter (fun d=>decide (d=x)))=[x] := by
  apply List.perm_singleton.mp
  apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ List.nodup_range) (by simp)).mpr
  intro d
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq,List.mem_singleton]
  exact ⟨And.right,fun e=>⟨e.symm ▸ h,e⟩⟩

theorem filtered_range_none (n x : Nat) (h : n≤x) :
    ((List.range n).filter (fun d=>decide (d=x)))=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro d hd
  have hh := List.mem_range.mp hd
  simp only [decide_eq_true_eq]
  omega

theorem retained_exact (i : Nat) (b : List Nat) (s : Nat) :
    (((retainedCutsAux i b).filter (fun p=>decide (p.2.sum=s))).map Prod.fst) =
      if s≤b.sum then [i+prefMax b (b.sum-s)] else [] := by
  induction b generalizing i with
  | nil =>
    by_cases h : s=0
    · subst s; simp [retainedCutsAux,prefMax]
    · have k : ¬s≤0 := by omega
      simp [retainedCutsAux,show ¬0=s by omega,k]
  | cons r t ih =>
    rw [retainedCutsAux,List.filter_append,List.map_append,ih (i+1),List.filter_map,List.map_map]
    by_cases hs : s≤t.sum
    · have none : ((List.range r).filter
          ((fun p : Nat × List Nat=>decide (p.2.sum=s)) ∘
            (fun d=>(i+d,(r-d)::t)))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        have q := List.mem_range.mp hd
        change ¬decide (r-d+t.sum=s)=true
        simp only [decide_eq_true_eq]
        omega
      have bt : s≤(r::t).sum := by simp; omega
      have rle : r≤(r::t).sum-s := by simp; omega
      rw [none,List.map_nil,List.nil_append,ite_eq_left hs,ite_eq_left bt]
      change [i+1+prefMax t (t.sum-s)] =
        [i+(if r≤(r+t.sum)-s then 1+prefMax t (r+t.sum-s-r) else r+t.sum-s)]
      rw [ite_eq_left (show r≤r+t.sum-s by omega),show r+t.sum-s-r=t.sum-s by omega]
      simp only [Nat.add_assoc]
    · rw [ite_eq_right hs,List.append_nil]
      by_cases ht : s≤r+t.sum
      · let d := r+t.sum-s
        have dn : d<r := by dsimp [d]; omega
        have e : ((List.range r).filter
          ((fun p : Nat × List Nat=>decide (p.2.sum=s)) ∘
            (fun j=>(i+j,(r-j)::t)))) = [d] := by
          rw [←filtered_range_single r d dn]
          apply List.filter_congr
          intro j hj
          have jr := List.mem_range.mp hj
          apply Bool.eq_iff_iff.mpr
          change decide (r-j+t.sum=s)=true ↔ decide (j=d)=true
          simp only [decide_eq_true_eq]
          dsimp [d]; omega
        rw [e]
        change [i+d] = if s≤r+t.sum then [i+(if r≤d then 1+prefMax t (d-r) else d)] else []
        rw [ite_eq_left ht,ite_eq_right (show ¬r≤d by omega)]
      · have no : ((List.range r).filter
          ((fun p : Nat × List Nat=>decide (p.2.sum=s)) ∘
            (fun j=>(i+j,(r-j)::t)))) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro j hj
          have jr := List.mem_range.mp hj
          change ¬decide (r-j+t.sum=s)=true
          simp only [decide_eq_true_eq]
          omega
        rw [no,List.map_nil]
        change []=if s≤r+t.sum then _ else _
        rw [ite_eq_right ht]


theorem rightRowsA_exact (s : Nat) (b : List Nat) :
    exactT s (rightRowsA (project b))=
      if s≤(project b).2 then [(project b).1+1] else [] := by
  unfold exactT rightRowsA
  rw [List.filter_map,List.map_map]
  change ((List.range ((project b).2+1)).filter (fun x=>decide (x=s))).map
      (fun _=>(project b).1+1)=_
  by_cases h : s≤(project b).2
  · rw [ite_eq_left h,filtered_range_single _ _ (by omega)]
    rfl
  · rw [ite_eq_right h,filtered_range_none _ _ (by omega),List.map_nil]

theorem exactT_rightRowsB (s : Nat) (b : List Nat) :
    exactT s (rightRowsB b)=
      if s≤(project b).2 then [prefMax b (b.sum-s)+1] else [] := by
  cases b with
  | nil =>
    by_cases h : s=0
    · subst s; rfl
    · have hs : ¬s≤0 := by omega
      simp [exactT,rightRowsB,project,show ¬0=s by omega,hs]
  | cons a t =>
    unfold exactT
    simp only [rightRowsB,List.filter_map,List.map_map]
    change ((retainedCutsAux 1 t).filter (fun p=>decide (p.2.sum=s))).map
      (fun p=>p.1+1)=_
    have eq : (a::t).sum-(a::t).headD 0=t.sum := by change a+t.sum-a=t.sum; omega
    change _=if s≤(a::t).sum-(a::t).headD 0 then [prefMax (a::t) ((a::t).sum-s)+1] else []
    change List.map (Nat.succ ∘ Prod.fst) _ = _
    rw [eq,←List.map_map (f:=Prod.fst) (g:=Nat.succ),retained_exact 1 t s]
    by_cases h : s≤t.sum
    · simp only [ite_eq_left h]
      change [(1+prefMax t (t.sum-s))+1]=
        [(if a≤a+t.sum-s then 1+prefMax t (a+t.sum-s-a) else a+t.sum-s)+1]
      rw [ite_eq_left (show a≤a+t.sum-s by omega),show a+t.sum-s-a=t.sum-s by omega]
    · simp only [ite_eq_right h,List.map_nil]

theorem exactT_flatMap {A : Type} (L : List A) (f : A→List (Nat × Nat)) (s : Nat) :
    exactT s (L.flatMap f)=L.flatMap (fun a=>exactT s (f a)) := by
  simp only [exactT,List.filter_flatMap,List.map_flatMap]

theorem flatMap_if (L : List (List Nat)) (s : Nat) (f : List Nat→Nat) :
    (L.flatMap (fun b=>if s≤(project b).2 then [f b] else []))=
      (L.filter (eligible s)).map f := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons,ih]
    by_cases h : s≤(project a).2
    · have hh : eligible s a=true := decide_eq_true h
      simp [h,hh]
    · have hh : eligible s a=false := decide_eq_false h
      simp [h,hh]

theorem exactT_fiber_perm (L R : List (Nat × Nat)) (h : ∀ s, (exactT s L).Perm (exactT s R)) :
    L.Perm R := by
  apply List.perm_iff_count.mpr
  intro ⟨x,s⟩
  have e := List.perm_iff_count.mp (h s) x
  unfold exactT at e
  simp only [List.count_eq_countP,List.countP_map,List.countP_filter] at e
  have cp (l : List (Nat × Nat)) :
      (l.countP (fun (a,b)=>(a == x) && decide (b=s))) = l.count (x,s) := by
    rw [List.count_eq_countP]
    apply List.countP_congr
    rintro ⟨a,b⟩ ha
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Prod.mk.injEq]
  simpa only [Function.comp_def,cp] using e

theorem right_aggregate_perm (B : List (List Nat))
    (H : ∀ s, ((jointAfter s B).map Prod.fst).Perm ((jointAfter s B).map Prod.snd)) :
    (B.flatMap (rightRowsA ∘ project)).Perm (B.flatMap rightRowsB) := by
  apply exactT_fiber_perm
  intro s
  rw [exactT_flatMap,exactT_flatMap]
  have a : (B.flatMap (fun b=>exactT s ((rightRowsA ∘ project) b))) =
      ((jointAfter s B).map Prod.fst).map Nat.succ := by
    simp only [Function.comp_apply,rightRowsA_exact]
    rw [flatMap_if,jointAfter,List.map_map,List.map_map]
    rfl
  have b : (B.flatMap (fun b=>exactT s (rightRowsB b))) =
      ((jointAfter s B).map Prod.snd).map Nat.succ := by
    simp only [exactT_rightRowsB]
    rw [flatMap_if,jointAfter,List.map_map,List.map_map]
    rfl
  rw [a,b]
  exact (H s).map _

theorem projected_children_permutation (B : List (List Nat))
    (H : ∀ s, ((jointAfter s B).map Prod.fst).Perm ((jointAfter s B).map Prod.snd)) :
    ((B.map project).flatMap aChildren).Perm
      ((B.flatMap compositionChildren).map project) := by
  rw [List.flatMap_map,List.map_flatMap]
  have partition {U V : Type} (X : List U) (f g : U→List V) :
      (X.flatMap (fun a=>f a++g a)).Perm ((X.flatMap f)++(X.flatMap g)) := by
    induction X with
    | nil => rfl
    | cons x t ih =>
      simp only [List.flatMap_cons]
      apply ((ih.append_left (f x++g x)).trans _)
      simp only [List.append_assoc]
      simpa only [List.append_assoc] using ((List.perm_append_comm (l₁:=g x) (l₂:=t.flatMap f)).append_right (t.flatMap g)).append_left (f x)
  have aa := partition B leftRowsB (rightRowsA ∘ project)
  have bb := partition B leftRowsB rightRowsB
  have ee : B.flatMap (fun a=>List.map project (compositionChildren a))=
      B.flatMap (fun a=>leftRowsB a++rightRowsB a) :=
    flatMap_congr_on _ _ _ (fun b _=>project_children b)
  change (B.flatMap (fun a=>leftRowsB a++(rightRowsA ∘ project) a)).Perm
    (B.flatMap (fun a=>(compositionChildren a).map project))
  rw [ee]
  exact aa.trans (((right_aggregate_perm B H).append_left _).trans bb.symm)

theorem projected_growth_if_marginals
    (H : ∀ n s, ((jointAfter s (compositions n)).map Prod.fst).Perm
      ((jointAfter s (compositions n)).map Prod.snd)) (n : Nat) :
    (aGeneration n).Perm ((compositions n).map project) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold aGeneration compositions
    exact (ih.flatMap_right _).trans (projected_children_permutation _ (H n))

theorem counts_if_joint_symmetry
    (H : ∀ n s, (jointAfter s (compositions n)).Perm ((jointAfter s (compositions n)).map Prod.swap))
    (n : Nat) : (aGeneration n).length=(compositions n).length := by
  have p := projected_growth_if_marginals (fun n s=>marginal_agreement_of_swapped _ (H n s)) n
  simpa only [List.length_map] using p.length_eq

end VincularFrontier
