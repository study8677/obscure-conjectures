import AllOrderDigonTransverse

namespace A359AllOrder
open Lean.Grind AwgnCompletion IntCap A359Topology
local notation "R" => RatCompletion

structure Polygon (n : Nat) where
  gen : Point R
  unit : gen.normSq=1
  period : gen.cpow n=Point.one
  faithful : Function.Injective (fun i : Fin n=>gen.cpow i.val)

noncomputable def Polygon.vert {n} (P : Polygon n) (i : Fin n) : Point R := P.gen.cpow i.val

theorem turn_one_right (p : Point R) : turn p Point.one=p := by
  apply point_ext_rc <;> grind [turn,Point.cmul,Point.one]

theorem turn_pows (p : Point R) (a b : Nat) : p.cpow (a+b)=turn (p.cpow a) (p.cpow b) := by
  induction b with
  | zero =>
    rw [Nat.add_zero,Point.cpow,turn_one_right]
  | succ b ih =>
    change turn (p.cpow (a+b)) p = turn (p.cpow a) (turn (p.cpow b) p)
    rw [ih,turn_assoc]

theorem cpow_unit (p : Point R) (h : p.normSq=1) (a : Nat) : (p.cpow a).normSq=1 := by
  induction a with
  | zero => grind [Point.cpow,Point.one,Point.normSq]
  | succ a ih =>
    change (turn (p.cpow a) p).normSq=1
    rw [norm_turn_unit _ _ ih,h]

theorem Polygon.vert_unit {n} (P : Polygon n) (i : Fin n) : (P.vert i).normSq=1 :=
  cpow_unit P.gen P.unit i.val

theorem Polygon.vert_injective {n} (P : Polygon n) : Function.Injective P.vert := P.faithful

theorem Polygon.gen_pow_multiple {n} (P : Polygon n) (d : Nat) :
    P.gen.cpow (n*d)=Point.one := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.mul_succ,turn_pows,ih,P.period,turn_identity]

theorem Polygon.gen_pow_mod {n} (P : Polygon n) (m : Nat) :
    P.gen.cpow (m%n)=P.gen.cpow m := by
  have h : m%n + n*(m/n)=m := Nat.mod_add_div m n
  have e : P.gen.cpow (m%n + n*(m/n))=P.gen.cpow (m%n) := by
    rw [turn_pows,P.gen_pow_multiple,turn_one_right]
  rwa [h,eq_comm] at e

def shifted {n} (k i : Fin n) : Fin n :=
  ⟨(k.val+i.val)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

theorem Polygon.shift_vert {n} (P : Polygon n) (k i : Fin n) :
    P.vert (shifted k i)=turn (P.vert k) (P.vert i) := by
  change P.gen.cpow ((k.val+i.val)%n)=_
  rw [P.gen_pow_mod,turn_pows]
  rfl

theorem shift_surjective {n} (k : Fin n) : Function.Surjective (shifted k) := by
  intro j
  by_cases h : k.val≤j.val
  · let i : Fin n := ⟨j.val-k.val,by have := j.isLt;omega⟩
    refine ⟨i,Fin.ext (a:=shifted k i) (b:=j) ?_⟩
    change (k.val+(j.val-k.val))%n=j.val
    have e : k.val+(j.val-k.val)=j.val := by omega
    rw [e,Nat.mod_eq_of_lt j.isLt]
  · let i : Fin n := ⟨j.val+n-k.val,by have := k.isLt;have := j.isLt;omega⟩
    refine ⟨i,Fin.ext (a:=shifted k i) (b:=j) ?_⟩
    change (k.val+(j.val+n-k.val))%n=j.val
    have e : k.val+(j.val+n-k.val)=j.val+n := by have := k.isLt;omega
    rw [e]
    have m := Nat.add_mod j.val n n
    rw [m,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt j.isLt]

theorem Polygon.shift_injective {n} (P : Polygon n) (k : Fin n) :
    Function.Injective (shifted k) := by
  intro i j h
  have e := congrArg P.vert h
  rw [P.shift_vert,P.shift_vert] at e
  exact P.vert_injective (turn_injective _ (P.vert_unit k) e)

noncomputable def Polygon.chord {n} (P : Polygon n) (i j : Fin n) (e : i≠j) : Carrier :=
  diameterCarrier (P.vert i) (P.vert j) (fun h=>e (P.vert_injective h))

theorem Polygon.chord_shift {n} (P : Polygon n) (k i j : Fin n) (e : i≠j) :
    (P.chord i j e).turn (P.vert k)=
      P.chord (shifted k i) (shifted k j) (fun h=>e (P.shift_injective k h)) := by
  apply Carrier.ext_fields
  · change A359AllOrder.turn (P.vert k) ((P.vert i).add (P.vert j))=
      (P.vert (shifted k i)).add (P.vert (shifted k j))
    rw [P.shift_vert,P.shift_vert]
    apply point_ext_rc <;> grind [turn,Point.cmul,Point.add]
  · change ((P.vert i).sub (P.vert j)).normSq=((P.vert (shifted k i)).sub (P.vert (shifted k j))).normSq
    rw [P.shift_vert,P.shift_vert]
    have e : (turn (P.vert k) (P.vert i)).sub (turn (P.vert k) (P.vert j)) =
      turn (P.vert k) ((P.vert i).sub (P.vert j)) := by
      apply point_ext_rc <;> grind [turn,Point.cmul,Point.sub]
    rw [e,norm_turn_unit _ _ (P.vert_unit k)]

noncomputable def Polygon.carriers {n} (P : Polygon n) : List Carrier := by
  classical
  exact (List.finRange n).flatMap (fun i=>(List.finRange n).filterMap (fun j=>
    if e : i=j then none else some (P.chord i j e)))

theorem Polygon.carriers_iff {n} (P : Polygon n) (a : Carrier) :
    a∈P.carriers ↔ ∃ i j : Fin n, ∃ h : i≠j,a=P.chord i j h := by
  classical
  unfold Polygon.carriers
  constructor
  · intro h
    obtain ⟨i,_,u⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,eq⟩ := List.mem_filterMap.mp u
    by_cases z : i=j
    · simp [z] at eq
    · exact ⟨i,j,z,by simpa [z,eq_comm] using eq⟩
  · rintro ⟨i,j,h,rfl⟩
    exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_filterMap.mpr ⟨j,by simp,by simp [h]⟩⟩

noncomputable def Polygon.corner {n} (P : Polygon n) (i : Fin n) : Point R := scale 2 (P.vert i)
noncomputable def Polygon.marks {n} (P : Polygon n) : List (Point R) := List.ofFn P.corner

theorem Polygon.corner_shift {n} (P : Polygon n) (k i : Fin n) :
    P.corner (shifted k i)=turn (P.vert k) (P.corner i) := by
  unfold Polygon.corner
  rw [P.shift_vert]
  apply point_ext_rc <;> grind [turn,Point.cmul,scale]

theorem Polygon.rotation {n} (P : Polygon n) (k : Fin n) :
    RotationOf P.carriers P.marks (P.vert k) := by
  refine ⟨P.vert_unit k,?_,?_⟩
  · intro c
    constructor
    · intro h
      obtain ⟨i,j,z,eq⟩ := (P.carriers_iff _).mp h
      obtain ⟨i₀,hi⟩ := shift_surjective k i
      obtain ⟨j₀,hj⟩ := shift_surjective k j
      have nz : i₀≠j₀ := fun e=>z (hi.symm.trans (e ▸ hj))
      have eq' := P.chord_shift k i₀ j₀ nz
      have bridge : P.chord (shifted k i₀) (shifted k j₀)
          (fun e=>nz (P.shift_injective k e)) = P.chord i j z := by
        apply Carrier.ext_fields
        · change (P.vert (shifted k i₀)).add (P.vert (shifted k j₀))=(P.vert i).add (P.vert j)
          rw [hi,hj]
        · change ((P.vert (shifted k i₀)).sub (P.vert (shifted k j₀))).normSq=((P.vert i).sub (P.vert j)).normSq
          rw [hi,hj]
      exact (P.carriers_iff _).mpr ⟨i₀,j₀,nz,carrier_turn_injective _ (P.vert_unit k) (eq.trans (eq'.trans bridge).symm)⟩
    · intro h
      obtain ⟨i,j,z,rfl⟩ := (P.carriers_iff _).mp h
      exact (P.carriers_iff _).mpr ⟨_,_,fun e=>z (P.shift_injective k e),P.chord_shift k i j z⟩
  · intro q
    unfold Polygon.marks
    simp only [List.mem_ofFn]
    constructor
    · rintro ⟨i,e⟩
      obtain ⟨j,hj⟩ := shift_surjective k i
      refine ⟨j,turn_injective _ (P.vert_unit k) ?_⟩
      rw [←P.corner_shift,hj,e]
    · rintro ⟨i,e⟩
      exact ⟨shifted k i,by rw [P.corner_shift,e]⟩

#print axioms Polygon.rotation
end A359AllOrder
