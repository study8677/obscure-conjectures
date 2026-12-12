import JointDistribution

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.RightRecords PoweredCatalan.Crossing PoweredCatalan.InversionGrowth

theorem histories_eq_of_word {n k d : Nat} (t : History n k) (u : History n d) (eq : t.word=u.word) :
    History.forest t=History.forest u ∧ t.code=u.code := by
  induction t generalizing d with
  | empty => cases u; exact ⟨rfl,rfl⟩
  | leaf p ih =>
    cases u with
    | leaf q =>
      have h := ih q (List.cons.inj eq).2
      simp only [History.forest,History.code,h.1,h.2]
      exact ⟨trivial,trivial⟩
    | wrap => cases (List.cons.inj eq).1
  | @wrap n k p a b ab bk ih =>
    cases u with
    | leaf => cases (List.cons.inj eq).1
    | @wrap _ j q aa _ ad dq =>
      have h := ih q (List.cons.inj eq).2
      have g := Prod.mk.inj (Option.some.inj (List.cons.inj eq).1)
      have ke : k=j := (history_forest_degree p).symm.trans
        ((congrArg Forest.len h.1).trans (history_forest_degree q))
      simp only [History.forest,History.code,h.1,h.2,g.1,g.2,ke]
      exact ⟨trivial,trivial⟩

noncomputable def inversionOf (n : Nat) (f : Forest) : List Nat := by
  classical
  exact if v : IsCallan n f then (List.range n).map (Classical.choose (forest_complete _ _ v)).code else []

theorem inversionOf_history {n k : Nat} (t : History n k) (f : Forest)
    (h : History.forest t=f) : inversionOf n f=(List.range n).map t.code := by
  have v : IsCallan n f := h ▸ history_callan t
  unfold inversionOf
  rw [dite_eq_left v]
  have q := Classical.choose_spec (forest_complete _ _ v)
  rw [(histories_eq_of_word _ _ (forest_word_unique _ _ (q.trans h.symm))).2]

def asSeq (e : List Nat) : Seq := fun i=>e[i]?.getD 0
def InversionAvoider (n : Nat) (e : List Nat) : Prop :=
  e.length=n ∧ Bounded n (asSeq e) ∧ Avoid n (asSeq e)

theorem asSeq_range (n : Nat) (e : Seq) :
    SameOn n (asSeq ((List.range n).map e)) e := by
  intro i hi
  have h : i<((List.range n).map e).length := by simpa using hi
  simp only [asSeq,List.getElem?_eq_getElem h,Option.getD_some,
    List.getElem_map,List.getElem_range]

theorem word_on_range (n : Nat) (w : List Nat) (h : w.length=n) :
    (List.range n).map (asSeq w)=w := by
  apply List.ext_getElem (by simp [h])
  intro i hi hj
  simp only [List.getElem_map,List.getElem_range,asSeq,List.getElem?_eq_getElem hj,Option.getD_some]

theorem inversionOf_valid (n : Nat) (f : Forest) (v : IsCallan n f) :
    InversionAvoider n (inversionOf n f) := by
  obtain ⟨t,ht⟩ := forest_complete n f v
  rw [inversionOf_history t f ht]
  have eq := asSeq_range n t.code
  exact ⟨by simp,fun i hi=>by rw [eq i hi]; exact t.bounded_code i hi,
    fun i j k ij jk kn=>by
      rw [eq i (by omega),eq j (by omega),eq k kn]
      exact t.avoid_code _ _ _ ij jk kn⟩

theorem inversionOf_injective (n : Nat) (f g : Forest) (v : IsCallan n f) (vg : IsCallan n g)
    (eq : inversionOf n f=inversionOf n g) : f=g := by
  obtain ⟨t,ht⟩ := forest_complete n f v
  obtain ⟨u,hu⟩ := forest_complete n g vg
  rw [inversionOf_history t f ht,inversionOf_history u g hu] at eq
  have same : SameOn n t.code u.code :=
    (asSeq_range n t.code).symm.trans (by rw [eq]; exact asSeq_range n u.code)
  exact ht.symm.trans ((histories_eq_of_word _ _ (t.word_unique u same)).1.trans hu)

theorem inversionOf_surjective (n : Nat) (e : List Nat) (v : InversionAvoider n e) :
    ∃ f, IsCallan n f ∧ inversionOf n f=e := by
  obtain ⟨t,h⟩ := history_complete n (asSeq e) v.2.1 v.2.2
  refine ⟨History.forest t,history_callan t,?_⟩
  rw [inversionOf_history t _ rfl]
  apply Eq.trans _ (word_on_range n e v.1)
  apply List.map_congr_left
  intro x hx
  exact h x (List.mem_range.mp hx)

def maxPositions (n : Nat) (e : Seq) : List Nat :=
  (List.range n).filter (fun i=>decide (e i=i))

def distinctValues (n : Nat) (e : Seq) : List Nat :=
  (List.range n).filter (fun a=> (List.range n).any (fun i=>decide (e i=a)))

def missingPositive (n : Nat) (e : Seq) : List Nat :=
  ((List.range n).map Nat.succ).filter (fun a=> !((List.range n).any (fun i=>decide (e i=a))))

theorem mem_distinctValues (n : Nat) (e : Seq) (v : Bounded n e) (x : Nat) :
    x∈distinctValues n e ↔ Used n e x := by
  simp only [distinctValues,List.mem_filter,List.mem_range,List.any_eq_true,decide_eq_true_eq,Used]
  exact ⟨And.right,fun ⟨i,hi,eq⟩=>⟨by have g:=v i hi; omega,⟨i,hi,eq⟩⟩⟩

theorem mem_missingPositive (n : Nat) (e : Seq) (x : Nat) :
    x∈missingPositive n e ↔ 0<x ∧ x≤n ∧ ¬Used n e x := by
  simp only [missingPositive,List.mem_filter,List.mem_map,List.mem_range,Bool.not_eq_true',
    Bool.eq_false_iff,Used]
  have h : ((List.range n).any (fun i=>decide (e i=x)))=true ↔ ∃ i, i<n ∧ e i=x := by
    rw [List.any_eq_true]
    simp only [List.mem_range,decide_eq_true_eq]
  simp only [ne_eq,h]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,h⟩
    exact ⟨by omega,by omega,h⟩
  · rintro ⟨h,hb,hf⟩
    exact ⟨⟨x-1,by omega,by omega⟩,hf⟩

theorem repeat_count (n : Nat) (e : Seq) (v : Bounded n e) (hn : 0<n) :
    n-(distinctValues n e).length=(missingPositive n e).length-1 := by
  let anyUse := fun a : Nat=>(List.range n).any (fun i=>decide (e i=a))
  have ae : anyUse 0=true := by
    apply List.any_eq_true.mpr
    exact ⟨0,List.mem_range.mpr hn,decide_eq_true (by have g:=v 0 hn; omega)⟩
  let L := (List.range n).map Nat.succ
  have part := countP_partition anyUse L
  simp only [List.countP_eq_length_filter] at part
  have ln : L.length=n := by simp [L]
  have p : (List.range n).filter anyUse=(List.range (n+1)).filter anyUse := by
    rw [List.range_succ,List.filter_append]
    have no : anyUse n=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨i,im,eq⟩ := List.any_eq_true.mp h
      have L := v i (List.mem_range.mp im)
      have f := of_decide_eq_true eq
      have bn := List.mem_range.mp im
      omega
    simp [no]
  rw [List.range_succ_eq_map,List.filter_cons,ae,ite_eq_left (show true=true from rfl)] at p
  have h := congrArg List.length p
  simp only [List.length_cons] at h
  change ((List.range n).filter anyUse).length=(L.filter anyUse).length+1 at h
  change n-((List.range n).filter anyUse).length=(L.filter fun a=> !(anyUse a)).length-1
  omega


theorem history_rpath_nodup {n k : Nat} (t : History n k) :
    (History.forest t).rpath.Nodup := by
  induction t with
  | empty => simp [History.forest,Forest.rpath]
  | leaf p ih =>
    rw [History.forest,addLeaf_rpath]
    exact nodup_map_on _ _ ih (fun _ _ _ _ e=>Nat.succ.inj e)
  | @wrap n k p a b ab bk ih =>
    have hv : b-1-a+(k-b+1)≤(History.forest p).len := by rw [history_forest_degree]; omega
    have hc : 0<k-b+1 := by omega
    rw [History.forest,addInternal_rpath _ _ _ hv hc]
    have nn := nodup_map_on Nat.succ _ ih (fun _ _ _ _ e=>Nat.succ.inj e)
    split
    · refine List.nodup_cons.mpr ⟨?_,nn⟩
      rintro m
      obtain ⟨x,hx,e⟩ := List.mem_map.mp m
      have z := (history_rpath_iff p x).mp hx
      omega
    · exact nn

theorem history_positions {n k : Nat} (t : History n k) (hn : 0<n) :
    (maxPositions n t.code).Perm (0::(History.forest t).rpath) := by
  apply perm_of_nodup_members _ _ (List.Pairwise.filter _ List.nodup_range)
    (List.nodup_cons.mpr ⟨fun h=>by have q:=(history_rpath_iff t 0).mp h; omega,history_rpath_nodup t⟩)
  intro x
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq,List.mem_cons,history_rpath_iff]
  by_cases e : x=0
  · subst x
    have z := t.bounded_code 0 hn
    have zz : t.code 0=0 := by omega
    simp [hn,zz]
  · have hp : 0<x := by omega
    simp [e,hp]

theorem history_missing {n k : Nat} (t : History n k) :
    (missingPositive n t.code).Perm (History.forest t).leaves := by
  have nlems := nodup_map_on Nat.succ (List.range n) List.nodup_range (fun _ _ _ _ e=>Nat.succ.inj e)
  apply perm_of_nodup_members _ _ (List.Pairwise.filter _ nlems)
    ((history_callan t).2.2.imp (fun h=>Nat.ne_of_lt h))
  intro x
  change x∈missingPositive n t.code ↔ x∈(History.forest t).leaves
  rw [mem_missingPositive,history_leaf_set]

abbrev FourStats := Nat × Nat × Nat × Nat

def permStats (p : List Nat) : FourStats :=
  ((rightMins p).length,(revLeftMins p).length,(marks p).length,(ascentTops p).length)

def inversionStats (e : List Nat) : FourStats :=
  let n := e.length
  let w := asSeq e
  ((zeros n w).length,(maxPositions n w).length,recordCount n w,n-(distinctValues n w).length)

def rowToFour (s : StrongRow) : FourStats :=
  (s.2.2.1,s.2.1.length+1,s.2.2.2,s.1.length-1)

theorem permStats_forest (n : Nat) (f : Forest) (v : IsCallan n f) (hn : 0<n) :
    permStats (lambda f)=rowToFour (strongRecord n f) := by
  obtain ⟨ln,norm,av⟩ := lambda_valid _ _ v
  have ne : lambda f≠[] := fun e=>by rw [e,List.length_nil] at ln; omega
  have s := psi_spec _ norm av
  have he := psi_lambda _ _ v
  rw [he] at s
  have p := congrArg List.length (s.path ne)
  simp only [List.length_map,List.length_cons] at p
  have lf := (s.leaves ne).length_eq
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil] at lf
  have le : (ascentTops (lambda f)).length=f.leaves.length-1 := by omega
  simp only [permStats,rowToFour,strongRecord,s.degrees,p,le]

theorem inversionStats_forest (n : Nat) (f : Forest) (v : IsCallan n f) (hn : 0<n) :
    inversionStats (inversionOf n f)=rowToFour (strongForest f) := by
  obtain ⟨t,ht⟩ := forest_complete n f v
  have eq := asSeq_range n t.code
  have nz := eq.zeros
  have nm : maxPositions n (asSeq ((List.range n).map t.code))=maxPositions n t.code := by
    unfold maxPositions
    apply List.filter_congr
    intro i hi
    rw [eq i (List.mem_range.mp hi)]
  have nr : recordCount n (asSeq ((List.range n).map t.code))=recordCount n t.code := by
    unfold recordCount
    apply List.countP_congr
    intro i hi
    rw [suffix_test_iff,suffix_test_iff]
    unfold SuffixMin
    have h := List.mem_range.mp hi
    constructor <;> intro a j ij jn <;> simpa only [eq i h,eq j jn] using a j ij jn
  have nd : distinctValues n (asSeq ((List.range n).map t.code))=distinctValues n t.code := by
    unfold distinctValues
    apply List.filter_congr
    intro i hi
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,List.mem_range,decide_eq_true_eq]
    exact ⟨fun ⟨x,hx,h⟩=>⟨x,hx,(eq x hx).symm.trans h⟩,
      fun ⟨x,hx,h⟩=>⟨x,hx,(eq x hx).trans h⟩⟩
  have hR := repeat_count n t.code t.bounded_code hn
  have hm := (history_positions t hn).length_eq
  have hl := (history_missing t).length_eq
  have sc := history_forest_score t
  simp only [show n≠0 by omega,ite_false] at sc
  simp only [inversionOf_history t f ht,inversionStats,List.length_map,List.length_range,
    rowToFour,strongForest,nz,nm,nr,nd,t.degree_code,t.records_code,hR,hm,hl,ht,sc,
    List.length_cons,intrinsic_nonempty _ (callan_nonempty_of_size v hn)]

noncomputable def permutationAvoiders (n : Nat) : List (List Nat) :=
  (allForests n).map lambda

noncomputable def inversionAvoiders (n : Nat) : List (List Nat) :=
  (allForests n).map (inversionOf n)

theorem permutationAvoiders_exact (n : Nat) (p : List Nat) :
    p∈permutationAvoiders n ↔ p.length=n ∧ PermWord p ∧ ¬Occurs p := by
  simp only [permutationAvoiders,List.mem_map,allForest_mem]
  exact ⟨fun ⟨f,v,h⟩=>h ▸ lambda_valid _ _ v,
    fun ⟨len,np,av⟩=>⟨psi p,len ▸ (psi_spec _ np av).callan,lambda_psi _ np av⟩⟩

theorem inversionAvoiders_exact (n : Nat) (e : List Nat) :
    e∈inversionAvoiders n ↔ InversionAvoider n e := by
  simp only [inversionAvoiders,List.mem_map,allForest_mem]
  exact ⟨fun ⟨f,v,h⟩=>h ▸ inversionOf_valid _ _ v,inversionOf_surjective _ _⟩

theorem permutationAvoiders_nodup (n : Nat) : (permutationAvoiders n).Nodup := by
  apply nodup_map_on _ _ (allForests_nodup _)
  intro f hf g hg he
  have q := congrArg psi he
  rwa [psi_lambda _ _ ((allForest_mem _ _).mp hf),psi_lambda _ _ ((allForest_mem _ _).mp hg)] at q

theorem inversionAvoiders_nodup (n : Nat) : (inversionAvoiders n).Nodup :=
  nodup_map_on _ _ (allForests_nodup _) (fun f hf g hg he=>
    inversionOf_injective n f g ((allForest_mem _ _).mp hf) ((allForest_mem _ _).mp hg) he)

/-- Lin–Fu Conjecture 4.2 / Beaton–Britt Conjecture 1.4.
Both lists enumerate exactly the indicated avoidance class without duplicates. -/
theorem four_statistics_equidistributed (n : Nat) :
    ((permutationAvoiders n).map permStats).Perm ((inversionAvoiders n).map inversionStats) := by
  cases n with
  | zero =>
    have p : permutationAvoiders 0=[[]] := rfl
    have i : inversionAvoiders 0=[[]] := by
      unfold inversionAvoiders
      have h := inversionOf_history History.empty Forest.nil rfl
      simp only [allForests,List.map_cons,List.map_nil,h,List.range_zero]
    rw [p,i]
    exact List.Perm.refl _
  | succ n =>
    have j := (joint_induction (n+1)).1.map rowToFour
    unfold permutationAvoiders inversionAvoiders
    rw [List.map_map,List.map_map]
    rw [List.map_map,List.map_map] at j
    apply List.Perm.trans _ (j.trans _)
    · exact List.Perm.of_eq (List.map_congr_left (fun f h=>permStats_forest _ f ((allForest_mem _ _).mp h) (by omega)))
    · exact List.Perm.of_eq (List.map_congr_left (fun f h=>(inversionStats_forest _ f ((allForest_mem _ _).mp h) (by omega)).symm))

end PoweredCatalan.CallanGrowth
