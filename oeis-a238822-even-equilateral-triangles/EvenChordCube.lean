import Lean

namespace EquilateralChord

abbrev Triple := Int × Int × Int

def foldTriple (x : Triple) : Triple :=
  ((x.1+x.2.1)/2,(x.2.1+x.2.2)/2,(x.2.2+x.1)/2)

def unfoldTriple (u : Triple) : Triple :=
  (u.1-u.2.1+u.2.2,u.1+u.2.1-u.2.2,-u.1+u.2.1+u.2.2)

def SameParity (x : Triple) : Prop :=
  x.1%2=x.2.1%2 ∧ x.1%2=x.2.2%2

def InCube (k : Int) (u : Triple) : Prop :=
  -k≤u.1 ∧ u.1≤k ∧ -k≤u.2.1 ∧ u.2.1≤k ∧ -k≤u.2.2 ∧ u.2.2≤k

def ValidOffsets (k : Int) (x : Triple) : Prop :=
  SameParity x ∧
  -3*k<x.1 ∧ x.1<3*k ∧ -3*k<x.2.1 ∧ x.2.1<3*k ∧ -3*k<x.2.2 ∧ x.2.2<3*k ∧
  -2*k≤x.1+x.2.1 ∧ x.1+x.2.1≤2*k ∧ -2*k≤x.2.1+x.2.2 ∧ x.2.1+x.2.2≤2*k ∧
  -2*k≤x.2.2+x.1 ∧ x.2.2+x.1≤2*k ∧
  -4*k≤x.1-x.2.1 ∧ x.1-x.2.1≤4*k ∧ -4*k≤x.2.1-x.2.2 ∧ x.2.1-x.2.2≤4*k ∧
  -4*k≤x.2.2-x.1 ∧ x.2.2-x.1≤4*k

def badCorners (k : Int) : List Triple :=
  [(k,k,-k),(k,-k,k),(-k,k,k),(-k,-k,k),(-k,k,-k),(k,-k,-k)]

theorem fold_after_unfold (v : Triple) : foldTriple (unfoldTriple v)=v := by
  rcases v with ⟨u,v,w⟩
  simp only [foldTriple,unfoldTriple,Prod.mk.injEq]
  omega

theorem unfold_after_fold (v : Triple) (h : SameParity v) :
    unfoldTriple (foldTriple v)=v := by
  rcases v with ⟨x,y,z⟩
  simp only [SameParity] at h
  simp only [foldTriple,unfoldTriple,Prod.mk.injEq]
  omega

theorem unfolded_parity (v : Triple) : SameParity (unfoldTriple v) := by
  rcases v with ⟨x,y,z⟩
  simp only [SameParity,unfoldTriple]
  omega

theorem cube_boundary_exact (k : Int) (v : Triple) (h : InCube k v) :
    (∀ x ∈ [(unfoldTriple v).1,(unfoldTriple v).2.1,(unfoldTriple v).2.2], -3*k<x ∧ x<3*k) ↔
      v∉badCorners k := by
  rcases v with ⟨u,v,w⟩
  simp [InCube] at h
  simp only [unfoldTriple,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,badCorners]
  constructor
  · intro S bad
    have hu := S _ (Or.inl rfl)
    have hv := S _ (Or.inr (Or.inl rfl))
    have hw := S _ (Or.inr (Or.inr rfl))
    rcases bad with h|h|h|h|h|h <;> omega
  · intro S x hx
    rcases hx with rfl|rfl|rfl <;> omega

theorem admissible_cube_iff (k : Int) (v : Triple) :
    ValidOffsets k (unfoldTriple v) ↔ InCube k v ∧ v∉badCorners k := by
  constructor
  · intro h
    have hc : InCube k v := by
      rcases v with ⟨u,v,w⟩
      simp only [ValidOffsets,unfoldTriple] at h
      simp only [InCube]
      omega
    have hb := (cube_boundary_exact k v hc).mp
    refine ⟨hc,hb ?_⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨h.2.1,h.2.2.1⟩
    · exact ⟨h.2.2.2.1,h.2.2.2.2.1⟩
    · exact ⟨h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
  · rintro ⟨hc,hv⟩
    have h := (cube_boundary_exact k v hc).mpr hv
    have hu := h (unfoldTriple v).1 (by simp)
    have hv' := h (unfoldTriple v).2.1 (by simp)
    have hw := h (unfoldTriple v).2.2 (by simp)
    rcases v with ⟨x,y,z⟩
    simp only [InCube,unfoldTriple] at hc hu hv' hw
    refine ⟨unfolded_parity _,?_⟩
    simp only [unfoldTriple]
    omega

theorem fold_admissible (k : Int) (x : Triple) (h : ValidOffsets k x) :
    InCube k (foldTriple x) ∧ foldTriple x∉badCorners k := by
  apply (admissible_cube_iff _ _).mp
  rwa [unfold_after_fold _ h.1]


def cross {α β : Type} (xs : List α) (ys : List β) : List (α×β) :=
  xs.flatMap (fun x=>ys.map (fun y=>(x,y)))

theorem cross_mem {α β : Type} (xs : List α) (ys : List β) (x : α) (y : β) :
    (x,y)∈cross xs ys ↔ x∈xs ∧ y∈ys := by
  simp [cross,Prod.mk.injEq]

theorem cross_length {α β : Type} (xs : List α) (ys : List β) :
    (cross xs ys).length=xs.length*ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    simp only [cross,List.flatMap_cons,List.length_append,List.length_map]
    rw [show ((List.flatMap (fun a=>List.map (fun b=>(a,b)) ys) xs)).length=(cross xs ys).length from rfl,ih]
    simp [Nat.succ_mul,Nat.add_comm]

theorem cross_nodup {α β : Type} (xs : List α) (ys : List β) (h : xs.Nodup) (v : ys.Nodup) :
    (cross xs ys).Nodup := by
  rw [cross,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro x _
    rw [List.pairwise_map]
    exact v.imp (fun hn e=>hn (congrArg Prod.snd e))
  · exact h.imp (fun ne a ha b hb e=>by
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
      exact ne (congrArg Prod.fst e))

def intInterval (k : Nat) : List Int :=
  (List.range (2*k+1)).map (fun t : Nat=>(t:Int)-(k:Int))

def cubePoints (k : Nat) : List Triple :=
  cross (intInterval k) (cross (intInterval k) (intInterval k))

theorem mem_interval (k : Nat) (t : Int) :
    t∈intInterval k ↔ -(k:Int)≤t ∧ t≤k := by
  rw [intInterval,List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    have h := List.mem_range.mp ha
    omega
  · rintro ⟨ha,hb⟩
    let v := (t+k).toNat
    have ev : (v:Int)=t+k := by
      dsimp [v]
      omega
    exact ⟨v,List.mem_range.mpr (by omega),by omega⟩

theorem mem_cube (k : Nat) (v : Triple) :
    v∈cubePoints k ↔ InCube k v := by
  rcases v with ⟨x,y,z⟩
  simp [cubePoints,cross_mem,mem_interval,InCube,and_assoc]

theorem cube_length (k : Nat) : (cubePoints k).length=(2*k+1)^3 := by
  simp [cubePoints,cross_length,intInterval,Nat.pow_succ,Nat.mul_assoc]

theorem interval_nodup (k : Nat) : (intInterval k).Nodup := by
  rw [intInterval,List.Nodup,List.pairwise_map]
  exact List.nodup_range.imp (fun h e=>h (by omega))

theorem cube_nodup (k : Nat) : (cubePoints k).Nodup :=
  cross_nodup _ _ (interval_nodup k) (cross_nodup _ _ (interval_nodup k) (interval_nodup k))

theorem corners_nodup (k : Nat) (hk : 0<k) : (badCorners k).Nodup := by
  have ne : (k:Int)≠-(k:Int) := by omega
  have ne' : -(k:Int)≠(k:Int) := Ne.symm ne
  simp [badCorners,Prod.mk.injEq,ne,ne']

theorem corners_in_cube (k : Nat) (v : Triple) (h : v∈badCorners k) :
    v∈cubePoints k := by
  rw [mem_cube]
  simp only [badCorners,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [InCube] <;> omega

theorem filter_partition_length {α : Type} (L : List α) (p : α→Bool) :
    (L.filter p).length+(L.filter (fun x=>!(p x))).length=L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases e : p x <;> simp [e] <;> omega

def goodCube (k : Nat) : List Triple :=
  (cubePoints k).filter (fun p=>!(badCorners k).contains p)

theorem count_corners_in_cube (k : Nat) (hk : 0<k) :
    ((cubePoints k).filter (fun p=>(badCorners k).contains p)).length=6 := by
  let bc := badCorners k
  let detected := (cubePoints k).filter (fun p=>bc.contains p)
  have p : detected.Perm bc := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (cube_nodup k)) (corners_nodup k hk)).mpr
    intro x
    simp only [List.mem_filter,List.contains_iff_mem]
    exact ⟨And.right,fun hm=>⟨corners_in_cube k x hm,hm⟩⟩
  exact p.length_eq

theorem goodCube_length (k : Nat) (hk : 0<k) :
    (goodCube k).length=(2*k+1)^3-6 := by
  have e := filter_partition_length (cubePoints k) (fun p=>(badCorners k).contains p)
  rw [count_corners_in_cube k hk,cube_length] at e
  unfold goodCube
  omega

def eligibleTriples (k : Nat) : List Triple := (goodCube k).map unfoldTriple

theorem eligibleTriples_exact (k : Nat) (x : Triple) :
    x∈eligibleTriples k ↔ ValidOffsets (k:Int) x := by
  rw [eligibleTriples,List.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    apply (admissible_cube_iff _ _).mpr
    have e := List.mem_filter.mp hv
    exact ⟨(mem_cube _ _).mp e.1,by simpa using e.2⟩
  · intro h
    have e := fold_admissible _ _ h
    exact ⟨foldTriple x,List.mem_filter.mpr ⟨(mem_cube _ _).mpr e.1,by simpa using e.2⟩,
      unfold_after_fold x h.1⟩

theorem eligibleTriples_nodup (k : Nat) : (eligibleTriples k).Nodup := by
  rw [eligibleTriples,List.Nodup,List.pairwise_map]
  exact (List.Pairwise.filter _ (cube_nodup k)).imp (fun h e=>h (by
    have p := congrArg foldTriple e
    simpa [fold_after_unfold] using p))

theorem eligibleTriples_length (k : Nat) (hk : 0<k) :
    (eligibleTriples k).length=(2*k+1)^3-6 := by simp [eligibleTriples,goodCube_length k hk]

end EquilateralChord
