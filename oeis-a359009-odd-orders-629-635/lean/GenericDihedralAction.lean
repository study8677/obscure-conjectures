import GenericFixedSlot
import GridSimilarity1155

namespace GeneralOddShell
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder Recovery1155
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

noncomputable def flipPoint (f : Bool) (x : Point R) : Point R :=
  if f then conj x else x

theorem flipPoint_twice (f : Bool) (x : Point R) : flipPoint f (flipPoint f x)=x := by
  cases f <;> simp [flipPoint,conj_twice]

theorem flipPoint_cont (f : Bool) : PlaneContinuous (flipPoint f) := by
  cases f
  · intro _ _ h
    exact h
  · intro _ _ h
    exact ⟨h.1,limit_neg _ _ h.2⟩

noncomputable def dihedralIso (u : Point R) (hu : u.normSq=1) (f : Bool) : AffineHomeo where
  to := fun x=>turn u (flipPoint f x)
  inv := fun x=>flipPoint f (turn (conj u) x)
  ti := fun x=>by rw [flipPoint_twice,turn_surj _ _ hu]
  it := fun x=>by rw [turn_undo _ _ hu,flipPoint_twice]
  ct := fun _ _ h=>turn_cont u _ _ (flipPoint_cont f _ _ h)
  ci := fun _ _ h=>flipPoint_cont f _ _ (turn_cont (conj u) _ _ h)

theorem transform_add (u : Point R) (hu : u.normSq=1) (f : Bool) (x y : Point R) :
    (dihedralIso u hu f).to (x.add y)=((dihedralIso u hu f).to x).add ((dihedralIso u hu f).to y) := by
  cases f <;> apply point_ext_rc <;>
    simp only [dihedralIso,flipPoint,Bool.false_eq_true,ite_false,ite_true,conj,turn,Point.cmul,Point.add] <;> grind only

theorem transform_distance (u : Point R) (hu : u.normSq=1) (f : Bool) (x y : Point R) :
    (((dihedralIso u hu f).to x).sub ((dihedralIso u hu f).to y)).normSq=(x.sub y).normSq := by
  have H (a b : Point R) : ((turn u a).sub (turn u b)).normSq=(a.sub b).normSq := by
    have e : (turn u a).sub (turn u b)=turn u (a.sub b) := by
      apply point_ext_rc <;> simp only [turn,Point.cmul,Point.sub] <;> grind only
    rw [e,turn_norm_all1155,hu,Semiring.one_mul]
  cases f
  · exact H x y
  · exact (H (conj x) (conj y)).trans (conjugate_distance1155 x y)

theorem transform_scale (u : Point R) (hu : u.normSq=1) (f : Bool) (c : R) (x : Point R) :
    (dihedralIso u hu f).to (scale c x)=scale c ((dihedralIso u hu f).to x) := by
  cases f <;> apply point_ext_rc <;>
    simp only [dihedralIso,flipPoint,Bool.false_eq_true,ite_false,ite_true,conj,turn,Point.cmul,A359AllOrder.scale] <;> grind only

def reflectFin {n : Nat} (i : Fin n) : Fin n :=
  ⟨(n-i.val)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem reflectFin_twice {n : Nat} (i : Fin n) : reflectFin (reflectFin i)=i := by
  apply Fin.ext
  change (n-(n-i.val)%n)%n=i.val
  have hi := i.isLt
  by_cases hz : i.val=0
  · simp [hz]
  · rw [Nat.mod_eq_of_lt (by omega : n-i.val<n),show n-(n-i.val)=i.val by omega,
        Nat.mod_eq_of_lt hi]

def symFin {n : Nat} (t : Nat) (f : Bool) (i : Fin n) : Fin n :=
  ⟨symIx n t f i.val, by
    have p := Nat.zero_lt_of_lt i.isLt
    unfold symIx
    split <;> exact Nat.mod_lt _ p⟩

theorem symFin_decompose {n : Nat} (t : Nat) (f : Bool) (i : Fin n) :
    symFin t f i=shifted ⟨t%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ (if f then reflectFin i else i) := by
  apply Fin.ext
  have hi := i.isLt
  cases f
  · change (t+i.val)%n=((t%n)+i.val)%n
    rw [Nat.mod_add_mod]
  · change (t+2*n-i.val)%n=((t%n)+(n-i.val)%n)%n
    rw [Nat.mod_add_mod,Nat.add_mod_mod,show t+2*n-i.val=(t+(n-i.val))+n by omega,Nat.add_mod_right]

theorem symFin_surjective {n : Nat} (hn : 0<n) (t : Nat) (f : Bool) :
    Function.Surjective (symFin (n:=n) t f) := by
  intro j
  obtain ⟨i,hi⟩ := shift_surjective (⟨t%n,Nat.mod_lt _ hn⟩ : Fin n) j
  cases f
  · exact ⟨i,(symFin_decompose t false i).trans hi⟩
  · refine ⟨reflectFin i,?_⟩
    rw [symFin_decompose]
    simpa only [ite_true,reflectFin_twice] using hi

theorem polygon_vert_reflect {n : Nat} (P : Polygon n) (i : Fin n) :
    P.vert (reflectFin i)=conj (P.vert i) := by
  have j := i.isLt
  change P.gen.cpow ((n-i.val)%n)=conj (P.gen.cpow i.val)
  rw [P.gen_pow_mod]
  have un := P.vert_unit i
  apply turn_injective (P.vert i) un
  change turn (P.gen.cpow i.val) (P.gen.cpow (n-i.val)) =
    turn (P.gen.cpow i.val) (conj (P.gen.cpow i.val))
  rw [←turn_pows,show i.val+(n-i.val)=n by omega,P.period,
      dualPhaseTurnComm1155 (P.gen.cpow i.val) (conj _)]
  exact (turn_conj_unit _ (cpow_unit P.gen P.unit i.val)).symm

theorem polygon_vert_transform {n : Nat} (P : Polygon n) (t : Nat) (f : Bool) (i : Fin n) :
    P.vert (symFin t f i)=
      (dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f).to (P.vert i) := by
  rw [symFin_decompose,P.shift_vert]
  have eq : P.vert ⟨t%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩=P.gen.cpow t :=
    P.gen_pow_mod t
  rw [eq]
  cases f
  · rfl
  · exact congrArg (turn (P.gen.cpow t)) (polygon_vert_reflect P i)

theorem symFin_injective {n : Nat} (P : Polygon n) (t : Nat) (f : Bool) :
    Function.Injective (symFin (n:=n) t f) := by
  intro a b h
  have h' := congrArg P.vert h
  rw [polygon_vert_transform,polygon_vert_transform] at h'
  let T := dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f
  have J := congrArg T.inv h'
  change T.inv (T.to (P.vert a))=T.inv (T.to (P.vert b)) at J
  rw [T.it,T.it] at J
  exact P.vert_injective J

noncomputable def carrierTransform (T : AffineHomeo) (A : Carrier) : Carrier :=
  ⟨T.to A.center,A.rsq,A.positive⟩

theorem carrierTransform_inj (T : AffineHomeo) : Function.Injective (carrierTransform T) := by
  intro A B h
  have x := congrArg (fun C=>T.inv C.center) h
  change T.inv (T.to A.center)=T.inv (T.to B.center) at x
  rw [T.it,T.it] at x
  have y := congrArg Carrier.rsq h
  change A.rsq=B.rsq at y
  exact Carrier.ext_fields x y

theorem carrierTransform_power (u : Point R) (hu : u.normSq=1) (f : Bool) (A : Carrier) (p : Point R) :
    let T := dihedralIso u hu f
    (carrierTransform T A).power (T.to p)=A.power p := by
  change (((dihedralIso u hu f).to p).sub ((dihedralIso u hu f).to A.center)).normSq-A.rsq=A.power p
  rw [transform_distance]
  rfl

theorem transform_chord {n : Nat} (P : Polygon n) (t : Nat) (f : Bool)
    (i j : Fin n) (ij : i≠j) :
    let T := dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f
    carrierTransform T (P.chord i j ij) =
      P.chord (symFin t f i) (symFin t f j) (fun e=>ij (symFin_injective P t f e)) := by
  let T := dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f
  apply Carrier.ext_fields
  · change T.to ((P.vert i).add (P.vert j))=(P.vert (symFin t f i)).add (P.vert (symFin t f j))
    rw [polygon_vert_transform,polygon_vert_transform]
    exact transform_add _ _ _ _ _
  · change ((P.vert i).sub (P.vert j)).normSq=
      ((P.vert (symFin t f i)).sub (P.vert (symFin t f j))).normSq
    rw [polygon_vert_transform,polygon_vert_transform,transform_distance]

theorem transform_corner {n : Nat} (P : Polygon n) (t : Nat) (f : Bool) (i : Fin n) :
    P.corner (symFin t f i) =
      (dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f).to (P.corner i) := by
  unfold Polygon.corner
  rw [polygon_vert_transform,transform_scale]

theorem transform_carrier_mem {n : Nat} (P : Polygon n) (t : Nat) (f : Bool)
    {A : Carrier} (h : A∈P.carriers) :
    carrierTransform (dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f) A∈P.carriers := by
  obtain ⟨i,j,ij,rfl⟩ := (P.carriers_iff _).mp h
  have e := transform_chord P t f i j ij
  exact (P.carriers_iff _).mpr ⟨_,_,_,e⟩

theorem transform_carrier_surj {n : Nat} (P : Polygon n) (t : Nat) (f : Bool)
    {A : Carrier} (h : A∈P.carriers) :
    ∃ B,B∈P.carriers ∧ carrierTransform (dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f) B=A := by
  obtain ⟨i,j,ij,rfl⟩ := (P.carriers_iff _).mp h
  have hn : 0<n := Nat.zero_lt_of_lt i.isLt
  obtain ⟨a,ha⟩ := symFin_surjective hn t f i
  obtain ⟨b,hb⟩ := symFin_surjective hn t f j
  have ab : a≠b := fun z=>ij (ha.symm.trans ((congrArg (symFin t f) z).trans hb))
  refine ⟨P.chord a b ab,(P.carriers_iff _).mpr ⟨_,_,_,rfl⟩,?_⟩
  have hT := transform_chord P t f a b ab
  refine hT.trans ?_
  apply Carrier.ext_fields
  · change (P.vert (symFin t f a)).add (P.vert (symFin t f b))=(P.vert i).add (P.vert j)
    rw [ha,hb]
  · change ((P.vert (symFin t f a)).sub (P.vert (symFin t f b))).normSq=((P.vert i).sub (P.vert j)).normSq
    rw [ha,hb]

theorem transform_mark_iff {n : Nat} (P : Polygon n) (t : Nat) (f : Bool) (p : Point R) :
    let T := dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f
    T.to p∈P.marks ↔ p∈P.marks := by
  let T := dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f
  change T.to p∈P.marks ↔ p∈P.marks
  unfold Polygon.marks
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨a,ha⟩ := symFin_surjective (Nat.zero_lt_of_lt i.isLt) t f i
    rw [←ha,transform_corner] at hi
    have e := congrArg T.inv hi
    change T.inv (T.to (P.corner a))=T.inv (T.to p) at e
    rw [T.it,T.it] at e
    exact ⟨a,e⟩
  · rintro ⟨i,rfl⟩
    exact ⟨symFin t f i,transform_corner P t f i⟩

theorem transform_regular_iff {n : Nat} (P : Polygon n) (t : Nat) (f : Bool) (p : Point R) :
    let T := dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f
    regular P.carriers P.marks (T.to p) ↔ regular P.carriers P.marks p := by
  let T := dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f
  have power (A : Carrier) : (carrierTransform T A).has (T.to p) ↔ A.has p := by
    unfold Carrier.has
    rw [carrierTransform_power]
  have mk := transform_mark_iff P t f p
  constructor
  · rintro ⟨mn,A,am,ap,U⟩
    obtain ⟨B,bm,h⟩ := transform_carrier_surj P t f am
    refine ⟨fun e=>mn (mk.mpr e),B,bm,(power B).mp (h ▸ ap),?_⟩
    intro C cm cp
    apply carrierTransform_inj T
    exact (U _ (transform_carrier_mem P t f cm) ((power C).mpr cp)).trans h.symm
  · rintro ⟨mn,A,am,ap,U⟩
    refine ⟨fun e=>mn (mk.mp e),carrierTransform T A,transform_carrier_mem P t f am,(power A).mpr ap,?_⟩
    intro C cm cp
    obtain ⟨B,bm,h⟩ := transform_carrier_surj P t f cm
    exact h.symm.trans (congrArg (carrierTransform T) (U B bm ((power B).mp (h ▸ cp))))

#print axioms transform_chord
#print axioms transform_regular_iff
end GeneralOddShell
