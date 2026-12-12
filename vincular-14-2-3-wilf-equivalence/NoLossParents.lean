import SeedBoundary

namespace VincularFrontier

def PositiveBlocks (b : List Nat) : Prop := ∀ x∈b,0<x

theorem sum_one_replicate (j : Nat) : (List.replicate j 1).sum=j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ,ih,Nat.add_comm]

theorem retained_total_le (i : Nat) (b : List Nat) (p : Nat × List Nat)
    (hb : PositiveBlocks b) (h : p∈retainedCutsAux i b) :
    p.1+p.2.sum≤i+b.sum := by
  induction b generalizing i p with
  | nil =>
    simp only [retainedCutsAux,List.mem_singleton] at h
    subst p
    exact Nat.le_refl _
  | cons x b ih =>
    simp only [retainedCutsAux,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      have jb := List.mem_range.mp hj
      change i+j+(x-j+b.sum)≤i+(x+b.sum)
      omega
    · have bt : PositiveBlocks b := fun z hz=>hb z (List.mem_cons_of_mem _ hz)
      have hx := hb x List.mem_cons_self
      have q := ih (i+1) p bt h
      change p.1+p.2.sum≤i+(x+b.sum)
      omega

theorem retained_of_no_loss (i : Nat) (b : List Nat) (p : Nat × List Nat)
    (hb : PositiveBlocks b) (h : p∈retainedCutsAux i b)
    (maximal : p.1+p.2.sum=i+b.sum) :
    (∃ j, b=List.replicate j 1 ∧ p=(i+j,[])) ∨
    (∃ j d c s, d<c ∧ b=List.replicate j 1++c::s ∧ p=(i+j+d,(c-d)::s)) := by
  induction b generalizing i p with
  | nil =>
    simp only [retainedCutsAux,List.mem_singleton] at h
    exact Or.inl ⟨0,rfl,h⟩
  | cons x b ih =>
    simp only [retainedCutsAux,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨0,j,x,b,List.mem_range.mp hj,rfl,rfl⟩
    · have bt : PositiveBlocks b := fun z hz=>hb z (List.mem_cons_of_mem _ hz)
      have hx := hb x List.mem_cons_self
      have q := retained_total_le (i+1) b p bt h
      have hx' : x=1 := by
        change p.1+p.2.sum=i+(x+b.sum) at maximal
        omega
      subst x
      have eq : p.1+p.2.sum=i+1+b.sum := by change p.1+p.2.sum=i+(1+b.sum) at maximal; omega
      rcases ih (i+1) p bt h eq with ⟨j,he,ep⟩|⟨j,d,c,s,dc,he,ep⟩
      · refine Or.inl ⟨j+1,by rw [he,List.replicate_succ],?_⟩
        rw [ep,show i+1+j=i+(j+1) by omega]
      · refine Or.inr ⟨j+1,d,c,s,dc,by rw [he,List.replicate_succ,List.cons_append],?_⟩
        rw [ep,show i+1+j=i+(j+1) by omega]

theorem append_ones_cut_end (i j : Nat) :
    (i+j,[])∈retainedCutsAux i (List.replicate j 1) := by
  induction j generalizing i with
  | zero => simp [retainedCutsAux]
  | succ j ih =>
    rw [List.replicate_succ,retainedCutsAux]
    apply List.mem_append_right
    simpa only [show i+(j+1)=i+1+j by omega] using ih (i+1)

theorem append_ones_cut_inside (i j d c : Nat) (s : List Nat) (dc : d<c) :
    (i+j+d,(c-d)::s)∈retainedCutsAux i (List.replicate j 1++c::s) := by
  induction j generalizing i with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,Nat.add_zero,retainedCutsAux]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨d,List.mem_range.mpr dc,rfl⟩)
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,retainedCutsAux]
    apply List.mem_append_right
    simpa only [show i+(j+1)=i+1+j by omega] using ih (i+1)

/-- Exact possible parents of a child of one greater mass. All parents are
counted separately; these sets are the all-retained branches of the growth. -/
theorem no_loss_child_iff (b c : List Nat) (hb : PositiveBlocks b) (hm : c.sum=b.sum+1) :
    c∈compositionChildren b ↔
      (∃ j, c=[j+1] ∧ b=List.replicate j 1) ∨
      (∃ j d x s, 0<x ∧ c=(j+d+1)::x::s ∧ b=List.replicate j 1++(x+d)::s) := by
  rw [compositionChildren,shiftedChildren 0]
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    rcases p with ⟨i,s⟩
    have e : i+s.sum=0+b.sum := by change i+1+s.sum=b.sum+1 at hm; omega
    rcases retained_of_no_loss 0 b (i,s) hb hp e with ⟨j,shape,eq⟩|⟨j,d,x,r,dx,shape,eq⟩
    · have ⟨r1,r2⟩ := Prod.mk.inj eq
      subst i; subst s
      exact Or.inl ⟨j,by simp,shape⟩
    · have ⟨r1,r2⟩ := Prod.mk.inj eq
      subst i; subst s
      have pos : 0<x-d := by omega
      exact Or.inr ⟨j,d,x-d,r,pos,by simp,by rw [show x-d+d=x by omega]; exact shape⟩
  · rintro (⟨j,rfl,rfl⟩|⟨j,d,x,s,hx,rfl,rfl⟩)
    · exact List.mem_map.mpr ⟨(j,[]),(by simpa only [Nat.zero_add] using append_ones_cut_end 0 j),rfl⟩
    · refine List.mem_map.mpr ⟨(j+d,x::s),?_,rfl⟩
      have h := append_ones_cut_inside 0 j d (x+d) s (by omega)
      simpa only [Nat.zero_add,Nat.add_sub_cancel] using h


theorem countP_compare {A : Type} (L : List A) (u v : A→Bool)
    (h : ∀ a∈L,u a=true → v a=true) : L.countP u ≤ L.countP v := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    have q := ih (fun x hx=>h x (by simp [hx]))
    simp only [List.countP_cons]
    by_cases e : u a=true
    · have w := h a (by simp) e
      simp [e,w,q]
    · have ne : u a=false := Bool.eq_false_iff.mpr e
      simp only [ne,Bool.false_eq_true,ite_false]
      split <;> omega

theorem children_nodup (b : List Nat) : (compositionChildren b).Nodup := by
  apply List.nodup_iff_count.mpr
  intro c
  rw [compositionChildren,shiftedChildren 0,List.count_eq_countP,List.countP_map]
  have pp := countP_compare (retainedCutsAux 0 b)
      (fun p=>(p.1+1)::p.2==c) (fun p=>decide (p.2.sum=c.tail.sum)) (by
    intro p _
    intro h
    have he := beq_iff_eq.mp h
    exact decide_eq_true (by rw [←he]; rfl))
  change (retainedCutsAux 0 b).countP (fun p=>(p.1+1)::p.2==c)≤1
  apply Nat.le_trans pp
  rw [List.countP_eq_length_filter]
  have w := congrArg List.length (retained_exact 0 b c.tail.sum)
  rw [List.length_map] at w
  rw [w]
  split <;> simp

theorem retained_positive (b : List Nat) (hb : PositiveBlocks b) (i : Nat)
    (p : Nat × List Nat) (h : p∈retainedCutsAux i b) : PositiveBlocks p.2 := by
  induction b generalizing i p with
  | nil =>
    simp only [retainedCutsAux,List.mem_singleton] at h
    simp [h,PositiveBlocks]
  | cons a b ih =>
    simp only [retainedCutsAux,List.mem_append] at h
    have ht : PositiveBlocks b := fun x hx=>hb x (List.mem_cons_of_mem _ hx)
    rcases h with h|h
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      have e := List.mem_range.mp hd
      intro x hx
      exact (List.mem_cons.mp hx).elim (fun he=>by omega) (ht x)
    · exact ih ht (i+1) p h

theorem child_pos_and_mass (b c : List Nat) (hb : PositiveBlocks b) (hc : c∈compositionChildren b) :
    PositiveBlocks c ∧ c.sum≤b.sum+1 := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (show c∈(retainedCutsAux 0 b).map (fun p=>(p.1+1)::p.2) by
    rwa [←shiftedChildren 0 b])
  refine ⟨?_,?_⟩
  · intro x hx
    exact (List.mem_cons.mp hx).elim (fun h=>by omega) (retained_positive b hb 0 p hp x)
  · have q := retained_total_le 0 b p hb hp
    change p.1+1+p.2.sum≤b.sum+1
    omega

theorem seedDesc_valid (k n : Nat) (b : List Nat) (h : b∈seedDesc k n) :
    PositiveBlocks b ∧ b.sum≤k+n := by
  induction n generalizing b with
  | zero =>
    simp only [seedDesc,List.mem_singleton] at h
    subst b
    refine ⟨?_,?_⟩
    · intro i hi
      have e := (List.mem_replicate.mp hi).2
      omega
    · rw [sum_one_replicate]
      omega
  | succ n ih =>
    unfold seedDesc at h
    obtain ⟨p,hp,hb⟩ := List.mem_flatMap.mp h
    have g := ih p hp
    have j := child_pos_and_mass p b g.1 hb
    exact ⟨j.1,by omega⟩

def noLossParents : List Nat → List (List Nat)
  | [] => []
  | [a] => [List.replicate (a-1) 1]
  | a::x::s => (List.range a).map (fun j=>List.replicate j 1 ++ (x+(a-1-j))::s)

theorem noLossParents_mem (p c : List Nat) (hp : PositiveBlocks p) (hc : PositiveBlocks c)
    (hm : c.sum=p.sum+1) : p∈noLossParents c ↔ c∈compositionChildren p := by
  rw [no_loss_child_iff p c hp hm]
  cases c with
  | nil => simp [noLossParents]
  | cons a t =>
    have ha := hc a List.mem_cons_self
    cases t with
    | nil =>
      simp only [noLossParents,List.mem_singleton,List.cons.injEq, and_true,reduceCtorEq,
        and_false,false_and,exists_false,or_false]
      exact ⟨fun h=>⟨a-1,by omega,h⟩,fun ⟨j,he,h⟩=>by rw [he,Nat.add_sub_cancel]; exact h⟩
    | cons x s =>
      simp only [noLossParents,List.mem_map,List.cons.injEq,reduceCtorEq,and_false]
      constructor
      · rintro ⟨j,jr,e⟩
        have b := List.mem_range.mp jr
        have hx := hc x (by simp)
        exact Or.inr ⟨j,a-1-j,x,s,hx,⟨by omega,rfl,rfl⟩,e.symm⟩
      · rintro (⟨j,⟨_,h⟩,_⟩|⟨j,d,u,v,hu,⟨eq,rfl,rfl⟩,e⟩)
        exact ⟨j,List.mem_range.mpr (by omega),by rw [show a-1-j=d by omega]; exact e.symm⟩


theorem map_nodup_on {A B : Type} (L : List A) (f : A→B) (h : L.Nodup)
    (inj : ∀ a∈L,∀ b∈L,f a=f b → a=b) : (L.map f).Nodup := by
  apply List.pairwise_map.mpr
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt e
  have eq := inj _ (List.getElem_mem hi) _ (List.getElem_mem hj) e
  exact (List.pairwise_iff_getElem.mp h) i j hi hj lt eq

theorem noLossParents_nodup (c : List Nat) (hc : PositiveBlocks c) :
    (noLossParents c).Nodup := by
  cases c with
  | nil => simp [noLossParents]
  | cons a t =>
    cases t with
    | nil => simp [noLossParents]
    | cons x s =>
      unfold noLossParents
      apply map_nodup_on _ _ List.nodup_range
      intro u hu v hv e
      have xu := hc x (by simp)
      have ua := List.mem_range.mp hu
      have va := List.mem_range.mp hv
      have contradict (j k : Nat) (jk : j<k) (ka : k<a)
          (E : List.replicate j 1 ++ (x+(a-1-j))::s =
            List.replicate k 1 ++ (x+(a-1-k))::s) : False := by
        have q := congrArg (fun w : List Nat=>w[j]?) E
        have left : (List.replicate j 1 ++ (x+(a-1-j))::s)[j]?=some (x+(a-1-j)) := by
          rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self,List.getElem?_cons_zero]
        have right : (List.replicate k 1 ++ (x+(a-1-k))::s)[j]?=some 1 := by
          rw [List.getElem?_append_left (by simpa using jk),List.getElem?_replicate_of_lt jk]
        change (List.replicate j 1 ++ (x+(a-1-j))::s)[j]?=
          (List.replicate k 1 ++ (x+(a-1-k))::s)[j]? at q
        rw [left,right] at q
        have u := Option.some.inj q
        omega
      by_cases h : u=v
      · exact h
      · by_cases uv : u<v
        · exact False.elim (contradict _ _ uv va e)
        · exact False.elim (contradict _ _ (by omega) ua e.symm)

theorem sum_pointwise_add {A : Type} (L : List A) (f g : A→Nat) :
    (L.map (fun a=>f a+g a)).sum=(L.map f).sum+(L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem sum_counts_flip (L R : List (List Nat)) :
    (L.map R.count).sum=(R.map L.count).sum := by
  induction L with
  | nil =>
    change 0=(R.map (fun _=>0)).sum
    induction R with
    | nil => rfl
    | cons r rs ir => simp only [List.map_cons,List.sum_cons,←ir,Nat.zero_add]
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    have e : (R.map (List.count · (a::t)))=
        R.map (fun x=>(if a==x then 1 else 0)+t.count x) := by
      apply List.map_congr_left
      intro x _
      rw [List.count_cons]
      omega
    rw [e,sum_pointwise_add]
    have g : (R.map (fun x=>if a==x then 1 else 0)).sum=R.count a := by
      clear ih e
      induction R with
      | nil => rfl
      | cons r rs ir =>
        rw [List.count_cons,List.map_cons,List.sum_cons,ir]
        have q : (r==a)=(a==r) := by
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq]
          exact eq_comm
        rw [q,Nat.add_comm]
    rw [g]

theorem noLossParent_mass (p c : List Nat) (hc : PositiveBlocks c)
    (h : p∈noLossParents c) : c.sum=p.sum+1 := by
  cases c with
  | nil => cases h
  | cons a t =>
    have q := hc a List.mem_cons_self
    cases t with
    | nil =>
      have e : p=List.replicate (a-1) 1 := List.mem_singleton.mp h
      rw [e,sum_one_replicate]
      change a+0=a-1+1
      omega
    | cons x s =>
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      have g := List.mem_range.mp hj
      rw [List.sum_append,sum_one_replicate,List.sum_cons,List.sum_cons,List.sum_cons]
      omega

theorem noLoss_count_reverse (k n : Nat) (c : List Nat) (hc : PositiveBlocks c)
    (hm : c.sum=k+n+1) :
    (seedDesc k (n+1)).count c = ((noLossParents c).map (seedDesc k n).count).sum := by
  rw [seedDesc,List.count_flatMap,←sum_counts_flip]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hv := seedDesc_valid k n p hp
  simp only [Function.comp_apply]
  rw [List.Nodup.count (children_nodup p),List.Nodup.count (noLossParents_nodup c hc)]
  have eq : c∈compositionChildren p ↔ p∈noLossParents c := by
    by_cases e : p.sum=k+n
    · apply Iff.symm
      exact noLossParents_mem p c hv.1 hc (by omega)
    · constructor
      · intro h
        have ba := (child_pos_and_mass p c hv.1 h).2
        omega
      · intro h
        have ba := noLossParent_mass p c hc h
        omega
  by_cases h : c∈compositionChildren p
  · rw [ite_eq_left h,ite_eq_left (eq.mp h)]
  · rw [ite_eq_right h,ite_eq_right (fun g=>h (eq.mpr g))]

end VincularFrontier
