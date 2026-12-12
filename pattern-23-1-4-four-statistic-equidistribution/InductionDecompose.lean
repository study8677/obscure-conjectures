import EmptyRight

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.Crossing PoweredCatalan.RightRecords

def splitLists : List Nat → List (List Nat × List Nat)
  | [] => [([],[])]
  | x::t => (splitLists t).map (fun p=>(x::p.1,p.2)) ++
            (splitLists t).map (fun p=>(p.1,x::p.2))

def nonminimumLabels (n : Nat) : List Nat := (List.range n).map (·+2)
def splitLabels (n : Nat) := splitLists (nonminimumLabels n)

theorem splitLists_exact (a L R : List Nat) (as : a.Pairwise (·≤·)) (nd : a.Nodup) :
    (L,R)∈splitLists a ↔ (L++R).Perm a ∧ L.Pairwise (·≤·) ∧ R.Pairwise (·≤·) := by
  induction a generalizing L R with
  | nil => cases L <;> cases R <;> simp [splitLists,List.perm_nil]
  | cons x t ih =>
    have bs := List.pairwise_cons.mp as
    have bN := List.nodup_cons.mp nd
    constructor
    · intro h
      simp only [splitLists,List.mem_append,List.mem_map,Prod.mk.injEq] at h
      rcases h with ⟨⟨A,B⟩,h,⟨rfl,rfl⟩⟩|⟨⟨A,B⟩,h,⟨rfl,rfl⟩⟩
      · obtain ⟨p,l,r⟩ := (ih _ _ bs.2 bN.2).mp h
        exact ⟨p.cons x, List.pairwise_cons.mpr ⟨fun y hy=>bs.1 _ (p.mem_iff.mp (List.mem_append_left _ hy)),l⟩,r⟩
      · obtain ⟨p,l,r⟩ := (ih _ _ bs.2 bN.2).mp h
        exact ⟨List.Perm.trans (List.perm_middle) (p.cons x),l,
          List.pairwise_cons.mpr ⟨fun y hy=>bs.1 _ (p.mem_iff.mp (List.mem_append_right _ hy)),r⟩⟩
    · rintro ⟨p,l,r⟩
      have hx := p.mem_iff.mpr (List.mem_cons_self ..)
      have hP : (L++R).Nodup := p.nodup_iff.mpr nd
      rcases List.mem_append.mp hx with e|e
      · cases L with
        | nil => cases e
        | cons y L =>
          have eq : x=y := by
            rcases List.mem_cons.mp e with e|he
            · exact e
            · have a := (List.pairwise_cons.mp l).1 x he
              have hne := (List.nodup_cons.mp (List.nodup_append.mp hP).1).1
              have ney : y≠x := fun eq=>hne (eq ▸ he)
              have ht : y∈t := by
                have w := p.mem_iff.mp (List.mem_append_left R List.mem_cons_self)
                exact (List.mem_cons.mp w).resolve_left ney
              have b := bs.1 y ht
              omega
          subst y
          exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(L,R),
            (ih _ _ bs.2 bN.2).mpr ⟨List.Perm.cons_inv p,(List.pairwise_cons.mp l).2,r⟩,rfl⟩))
      · cases R with
        | nil => cases e
        | cons y R =>
          have eq : x=y := by
            rcases List.mem_cons.mp e with e|he
            · exact e
            · have a := (List.pairwise_cons.mp r).1 x he
              have hne := (List.nodup_cons.mp (List.nodup_append.mp hP).2.1).1
              have ney : y≠x := fun eq=>hne (eq ▸ he)
              have ht : y∈t := by
                have w := p.mem_iff.mp (List.mem_append_right L List.mem_cons_self)
                exact (List.mem_cons.mp w).resolve_left ney
              have b := bs.1 y ht
              omega
          subst y
          have p' : (x::(L++R)).Perm (x::t) := List.perm_middle.symm.trans p
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(L,R),
            (ih _ _ bs.2 bN.2).mpr ⟨p'.cons_inv,l,(List.pairwise_cons.mp r).2⟩,rfl⟩))

theorem splitLists_nodup (a : List Nat) (as : a.Pairwise (·≤·)) (nd : a.Nodup) :
    (splitLists a).Nodup := by
  induction a with
  | nil => simp [splitLists]
  | cons x t ih =>
    have ts := (List.pairwise_cons.mp as).2
    have tn := List.nodup_cons.mp nd
    simp only [splitLists,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · apply nodup_map_on _ _ (ih ts tn.2)
      intro ⟨L,R⟩ _ ⟨A,B⟩ _ eq
      simpa using eq
    · apply nodup_map_on _ _ (ih ts tn.2)
      intro ⟨L,R⟩ _ ⟨A,B⟩ _ eq
      simpa using eq
    · intro _ h _ k e
      obtain ⟨⟨L,R⟩,hL,rfl⟩ := List.mem_map.mp h
      obtain ⟨⟨A,B⟩,hR,rfl⟩ := List.mem_map.mp k
      have cross : x::L=A := (Prod.mk.inj e).1
      have mem : x∈A := cross ▸ List.mem_cons_self ..
      have ha := ((splitLists_exact _ _ _ ts tn.2).mp hR).1
      exact tn.1 (ha.mem_iff.mp (List.mem_append_left _ mem))

theorem nonminimum_eq (n : Nat) :
    1::nonminimumLabels n=(List.range (n+1)).map Nat.succ := by
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  rfl

theorem splitLabels_exact (n : Nat) (L R : List Nat) :
    (L,R)∈splitLabels n ↔
      (L++1::R).Perm ((List.range (n+1)).map Nat.succ) ∧
        L.Pairwise (·≤·) ∧ R.Pairwise (·≤·) := by
  have as : (nonminimumLabels n).Pairwise (·≤·) := by
    unfold nonminimumLabels
    exact List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h=>by omega))
  have nd : (nonminimumLabels n).Nodup := by
    have h := List.nodup_range (n:=n+1)
    have l : ((List.range (n+1)).map Nat.succ).Nodup := nodup_map_on _ _ h (fun _ _ _ _ eq=>Nat.succ.inj eq)
    rw [←nonminimum_eq] at l
    exact (List.nodup_cons.mp l).2
  unfold splitLabels
  rw [splitLists_exact _ _ _ as nd,←nonminimum_eq]
  exact and_congr_left (fun _=>⟨fun h=>List.perm_middle.trans (h.cons 1),
    fun h=>List.Perm.cons_inv (List.perm_middle.symm.trans h)⟩)

theorem splitLabels_nodup (n : Nat) : (splitLabels n).Nodup := by
  apply splitLists_nodup
  · unfold nonminimumLabels
    exact List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h=>by omega))
  · have l : ((List.range (n+1)).map Nat.succ).Nodup :=
      nodup_map_on _ _ List.nodup_range (fun _ _ _ _ eq=>Nat.succ.inj eq)
    rw [←nonminimum_eq] at l
    exact (List.nodup_cons.mp l).2


structure LabelSplit (n : Nat) (L R : List Nat) : Prop where
  normalized : PermWord (L++1::R)
  size : L.length+R.length=n
  sortedL : L.Pairwise (·≤·)
  sortedR : R.Pairwise (·≤·)

theorem splitLabel_mem (n : Nat) (L R : List Nat) :
    (L,R)∈splitLabels n ↔ LabelSplit n L R := by
  rw [splitLabels_exact]
  constructor
  · rintro ⟨p,l,r⟩
    have e := p.length_eq
    simp only [List.length_append,List.length_cons,List.length_map,List.length_range] at e
    exact ⟨by unfold PermWord; rwa [show (L++1::R).length=n+1 from p.length_eq.trans (by simp)],
      by omega,l,r⟩
  · intro d
    have e : (L++1::R).length=n+1 := by simp; have h := d.size; omega
    have p := d.normalized
    unfold PermWord at p
    rw [e] at p
    exact ⟨p,d.sortedL,d.sortedR⟩

theorem ordered_of_sorted (w : List Nat) (h : w.Pairwise (·≤·)) : ordered w=w :=
  sorted_perm_eq _ _ (ordered_sorted _) h (ordered_perm _)

theorem permword_size (n : Nat) (L R : List Nat) (d : LabelSplit n L R) :
    (L++1::R).length=n+1 := by
  have k := d.size
  simp; omega

theorem lambdaFuel_stable (b m n : Nat) (f : Forest) (v : IsCallan n f)
    (bm : n≤b) (mm : n≤m) :
    lambdaFuel b f=lambdaFuel m f := by
  induction b generalizing m n f with
  | zero =>
    have h : n=0 := by omega
    subst n
    rw [callan_zero_nil v]
    cases m <;> rfl
  | succ b ih =>
    cases m with
    | zero =>
      have h : n=0 := by omega
      subst n
      rw [callan_zero_nil v]
      rfl
    | succ m =>
      cases n with
      | zero => rw [callan_zero_nil v]; rfl
      | succ n =>
        obtain ⟨L,V,R,U,d⟩ := decode_step n f v
        have sz : f.labels.length=n+1 := v.1.length_eq.trans (by simp)
        simp only [lambdaFuel,sz,d.read]
        have br := d.size
        rw [ih m L.length V d.low (by omega) (by omega),
          ih m R.length (phi _ U) (phi_valid _ _ d.up) (by omega) (by omega)]

theorem lambdaFuel_eq_lambda (b n : Nat) (f : Forest) (v : IsCallan n f)
    (bound : n≤b) : lambdaFuel b f=lambda f :=
  lambdaFuel_stable b _ _ _ v bound (v.1.length_eq.symm ▸ by simp)

def assembled (n : Nat) (L R : List Nat) (V U : Forest) : Forest :=
  sourceAttach L (n+1) (upperForest R U) V

def splitWord (L R : List Nat) (V U : Forest) : List Nat :=
  liftRanks L (lambda V) ++ 1 :: liftRanks R (lambda (phi R.length U))

theorem assembled_read (n : Nat) (L R : List Nat) (d : LabelSplit n L R)
    (V U : Forest) (vl : IsCallan L.length V) (vr : IsCallan R.length U) :
    sourceUnattach (assembled n L R V U) (n+1)=some (L,V,R,U) := by
  have nd := split_nodup _ _ d.normalized
  have lb : ∀ x∈L,0<x ∧ x≤n+1 := by
    intro x hx
    have q := split_bounds _ _ d.normalized x (List.mem_append_left _ hx)
    rw [permword_size _ _ _ d] at q
    exact ⟨by omega,q.2⟩
  have rb : ∀ x∈R,0<x := by
    intro x hx
    have q := (split_bounds _ _ d.normalized x (List.mem_append_right _ hx)).1
    omega
  simp only [assembled,sourceUnattach_psi_step _ _ _ _ _ vr vl nd.1 nd.2 lb rb,
    ordered_of_sorted _ d.sortedL,ordered_of_sorted _ d.sortedR]

theorem lambda_assembled (n : Nat) (L R : List Nat) (d : LabelSplit n L R)
    (V U : Forest) (vl : IsCallan L.length V) (vr : IsCallan R.length U)
    (va : IsCallan (n+1) (assembled n L R V U)) :
    lambda (assembled n L R V U)=splitWord L R V U := by
  have sz : (assembled n L R V U).labels.length=n+1 := va.1.length_eq.trans (by simp)
  have small := d.size
  unfold lambda splitWord
  rw [sz,lambdaFuel,sz,assembled_read _ _ _ d _ _ vl vr]
  change liftRanks L (lambdaFuel n V)++[1]++liftRanks R (lambdaFuel n (phi R.length U))=_
  rw [lambdaFuel_eq_lambda n _ _ vl (by omega),
    lambdaFuel_eq_lambda n _ _ (phi_valid _ _ vr) (by omega)]
  simp

theorem upper_of_perm (R r : List Nat) (pr : r.Perm R) (_sr : R.Pairwise (·≤·)) (U : Forest) :
    upperForest r U=upperForest R U := by
  have e : ordered r=ordered R := sorted_perm_eq _ _ (ordered_sorted _) (ordered_sorted _)
    (((ordered_perm _).trans pr).trans (ordered_perm _).symm)
  have g : liftUpper r=liftUpper R := by funext i; simp only [liftUpper,valueAt,e]
  simp only [upperForest,g]

theorem attach_of_perm (L l : List Nat) (pl : l.Perm L) (n : Nat) (U V : Forest)
    (v : IsCallan L.length V) :
    sourceAttach l n U V=sourceAttach L n U V := by
  have e : ordered l=ordered L := sorted_perm_eq _ _ (ordered_sorted _) (ordered_sorted _)
    (((ordered_perm _).trans pl).trans (ordered_perm _).symm)
  have v' : IsCallan l.length V := pl.length_eq.symm ▸ v
  rw [sourceAttach_eq _ _ _ _ v',sourceAttach_eq _ _ _ _ v]
  have g : liftLeft l n=liftLeft L n := by funext i; simp only [liftLeft,valueAt,e,pl.length_eq]
  simp only [lastTree,g]

theorem first_part_word (n : Nat) (L R : List Nat) (d : LabelSplit n L R)
    (V : Forest) (v : IsCallan L.length V) :
    let l := liftRanks L (lambda V)
    l.Perm L ∧ standard l=lambda V ∧
      (l≠[] → V.leaves.Perm (((ascentTops (standard l)).map (fun x=>x-1))++[l.length])) := by
  let l := liftRanks L (lambda V)
  have h := lambda_valid _ _ v
  have p := liftRanks_perm L _ h.2.1 h.1
  have s := standard_liftRanks L _ h.2.1 h.1 d.sortedL (split_nodup _ _ d.normalized).1
  refine ⟨p,s,?_⟩
  intro ne
  have nl : lambda V≠[] := fun e=>ne (by simp [liftRanks,e])
  have g := (psi_spec _ h.2.1 h.2.2).leaves nl
  rw [psi_lambda _ _ v] at g
  change V.leaves.Perm (((ascentTops (standard l)).map (fun x=>x-1))++[l.length])
  rwa [s,p.length_eq,←h.1]

def eligible (n : Nat) (L R F : List Nat) : Bool :=
  R.all (fun r=>F.all (fun x=>decide (r-1<liftLeft L (n+1) x)))

theorem eligible_iff_cross (n : Nat) (L R : List Nat) (d : LabelSplit n L R)
    (V : Forest) (v : IsCallan L.length V) :
    let l := liftRanks L (lambda V)
    eligible n L R V.leaves=true ↔ CrossBound l R := by
  let l := liftRanks L (lambda V)
  obtain ⟨p,s,leaf⟩ := first_part_word n L R d V v
  have ne : l=[] ↔ L=[] := by rw [←List.length_eq_zero_iff,←List.length_eq_zero_iff,p.length_eq]
  by_cases emp : L=[]
  · have t : l=[] := ne.mpr emp
    have z : V=.nil := callan_zero_nil (by simpa [emp] using v)
    change eligible n L R V.leaves=true ↔ CrossBound l R
    rw [z,t]
    simp [eligible,CrossBound,Forest.leaves,ascentTops,List.all_eq_true]
  · have nL : l≠[] := fun e=>emp (ne.mp e)
    have v' : IsCallan l.length V := p.length_eq.symm ▸ v
    have e : ordered l=ordered L :=
      sorted_perm_eq _ _ (ordered_sorted _) (ordered_sorted _)
        (((ordered_perm _).trans p).trans (ordered_perm _).symm)
    have le := lastTree_leaves_formula l (n+1) V v' leaf
    rw [lastTree_leaves_nonemptyL _ _ _ v' nL] at le
    have le' : (V.leaves.map (liftLeft L (n+1))).Perm
        (((ascentTops l).map (fun x=>x-1))++[n+1]) := by
      have g : liftLeft l (n+1)=liftLeft L (n+1) := by
        funext i; simp only [liftLeft,valueAt,e,show l.length=L.length from p.length_eq]
      simpa only [g] using le
    have boundR : ∀ r∈R,1<r ∧ r≤n+1 := by
      intro r hr
      have q := split_bounds _ _ d.normalized r (List.mem_append_right _ hr)
      rwa [permword_size _ _ _ d] at q
    have boundL : ∀ a∈l,1<a := by
      intro a ha
      exact (split_bounds _ _ d.normalized a (List.mem_append_left _ (p.mem_iff.mp ha))).1
    simp only [eligible,List.all_eq_true,decide_eq_true_eq]
    change (∀ r∈R,∀ x∈V.leaves,r-1<liftLeft L (n+1) x) ↔ CrossBound l R
    constructor
    · intro ht a ha r hr
      have hm : a-1∈((ascentTops l).map (fun x=>x-1))++[n+1] :=
        List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (le'.mem_iff.mpr hm)
      have q := ht r hr x hx
      have hpa := boundL a (ascentTops_mem _ _ ha)
      omega
    · intro ht r hr x hx
      rcases List.mem_append.mp (le'.mem_iff.mp (List.mem_map.mpr ⟨x,hx,rfl⟩)) with g|g
      · obtain ⟨a,ha,e⟩ := List.mem_map.mp g
        have q := ht a ha r hr
        have qR := boundR r hr
        rw [←e]
        omega
      · have q := boundR r hr
        simp only [List.mem_singleton] at g
        omega

theorem assembled_valid_iff (n : Nat) (L R : List Nat) (d : LabelSplit n L R)
    (V U : Forest) (vl : IsCallan L.length V) (vr : IsCallan R.length U) :
    IsCallan (n+1) (assembled n L R V U) ↔ eligible n L R V.leaves=true := by
  let l := liftRanks L (lambda V)
  obtain ⟨p,_,leaf⟩ := first_part_word n L R d V vl
  have v' : IsCallan l.length V := p.length_eq.symm ▸ vl
  have e : (l++1::R).length=n+1 := (p.append (.refl (1::R))).length_eq.trans (permword_size _ _ _ d)
  have norm : PermWord (l++1::R) := by
    unfold PermWord
    rw [e,←permword_size _ _ _ d]
    exact (p.append (.refl _)).trans d.normalized
  have eq : eligible n L R V.leaves=true ↔ CrossBound l R := eligible_iff_cross n L R d V vl
  rw [eq]
  change IsCallan (n+1) (assembled n L R V U) ↔ CrossBound l R
  rw [assembled,←attach_of_perm L l p _ _ _ vl]
  exact ⟨sourceAttach_cross_reverse _ _ _ _ _ norm vr v' leaf,
    fun c=>sourceAttach_valid _ _ _ _ _ e norm c vr v' leaf⟩


def assembledList (n : Nat) (L R : List Nat) : List Forest :=
  ((allForests L.length).filter (fun V=>eligible n L R V.leaves)).flatMap
    (fun V=>(allForests R.length).map (assembled n L R V))

theorem assembledList_mem (n : Nat) (L R : List Nat) (f : Forest) :
    f∈assembledList n L R ↔
    ∃ V U, IsCallan L.length V ∧ IsCallan R.length U ∧ eligible n L R V.leaves=true ∧
      f=assembled n L R V U := by
  unfold assembledList
  simp only [List.mem_flatMap,List.mem_map,List.mem_filter,allForest_mem]
  exact ⟨fun ⟨V,⟨vl,e⟩,U,vr,eq⟩=>⟨V,U,vl,vr,e,eq.symm⟩,
    fun ⟨V,U,vl,vr,e,eq⟩=>⟨V,⟨vl,e⟩,U,vr,eq.symm⟩⟩

theorem assembledLists_all (n : Nat) :
    ((splitLabels n).flatMap (fun p=>assembledList n p.1 p.2)).Perm (allForests (n+1)) := by
  refine perm_of_nodup_members _ _ ?_ (allForests_nodup _) ?_
  · apply PoweredCatalan.SwitchWords.nodup_flatMap_disjoint _ _ (splitLabels_nodup n)
    · intro ⟨L,R⟩ hp
      have d := (splitLabel_mem n L R).mp hp
      unfold assembledList
      apply PoweredCatalan.SwitchWords.nodup_flatMap_disjoint _ _ (List.Pairwise.filter _ (allForests_nodup _))
      · intro V hV
        have vl := (allForest_mem _ _).mp (List.mem_filter.mp hV).1
        apply nodup_map_on _ _ (allForests_nodup _)
        intro U hu W hw e
        have g := congrArg (fun f=>sourceUnattach f (n+1)) e
        rw [assembled_read n L R d V U vl ((allForest_mem _ _).mp hu),
          assembled_read n L R d V W vl ((allForest_mem _ _).mp hw)] at g
        exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Option.some.inj g)).2).2).2
      · intro V hV V' hV' f hF hG
        obtain ⟨U,hu,e⟩ := List.mem_map.mp hF
        obtain ⟨W,hw,e'⟩ := List.mem_map.mp hG
        have g := congrArg (fun f=>sourceUnattach f (n+1)) (e.trans e'.symm)
        rw [assembled_read n L R d V U ((allForest_mem _ _).mp (List.mem_filter.mp hV).1) ((allForest_mem _ _).mp hu),
          assembled_read n L R d V' W ((allForest_mem _ _).mp (List.mem_filter.mp hV').1) ((allForest_mem _ _).mp hw)] at g
        exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj g)).2).1
    · intro ⟨L,R⟩ hL ⟨P,Q⟩ hP f hf hg
      obtain ⟨V,U,vl,vr,el,ef⟩ := (assembledList_mem n L R f).mp hf
      obtain ⟨X,Y,xl,yr,ep,eg⟩ := (assembledList_mem n P Q f).mp hg
      have he := congrArg (fun f=>sourceUnattach f (n+1)) (ef.symm.trans eg)
      rw [assembled_read n L R ((splitLabel_mem _ _ _).mp hL) _ _ vl vr,
        assembled_read n P Q ((splitLabel_mem _ _ _).mp hP) _ _ xl yr] at he
      have g := Option.some.inj he
      exact Prod.ext (Prod.mk.inj g).1 (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj g).2).2).1
  · intro f
    rw [allForest_mem,List.mem_flatMap]
    constructor
    · rintro ⟨⟨L,R⟩,hs,hf⟩
      obtain ⟨V,U,vl,vr,el,rfl⟩ := (assembledList_mem n L R f).mp hf
      exact (assembled_valid_iff _ _ _ ((splitLabel_mem _ _ _).mp hs) _ _ vl vr).mpr el
    · intro vf
      obtain ⟨L,V,R,U,d⟩ := decode_step n f vf
      have lab : LabelSplit n L R := ⟨d.norm,d.size,d.sortedL,d.sortedR⟩
      have h := d.rebuild L R (.refl _) (.refl _)
      refine ⟨(L,R),(splitLabel_mem _ _ _).mpr lab,(assembledList_mem n L R f).mpr
        ⟨V,U,d.low,d.up,?_,h.symm⟩⟩
      apply (assembled_valid_iff _ _ _ lab _ _ d.low d.up).mp
      unfold assembled
      rwa [h]

end PoweredCatalan.CallanGrowth
