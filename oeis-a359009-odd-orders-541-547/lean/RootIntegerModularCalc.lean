import RootIntegerModulus
namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion
local notation "𝟙" => (Point.one : Point R)
local notation "𝟘" => (⟨0,0⟩ : Point R)
local infixl:70 " *ₚ " => turn
local infixl:65 " +ₚ " => Point.add
local infixl:65 " -ₚ " => Point.sub

noncomputable def rootCast (k : Int) : Point R := ⟨(k:R),0⟩

theorem rootCast_add (a b : Int) : rootCast (a+b)=rootCast a +ₚ rootCast b := by
  apply point_ext_rc <;> grind only [rootCast,Point.add]

theorem rootCast_sub (a b : Int) : rootCast (a-b)=rootCast a -ₚ rootCast b := by
  apply point_ext_rc <;> grind only [rootCast,Point.sub]

theorem rootCast_times (k : Int) (x : Point R) : rootCast k *ₚ x=scale (k:R) x := by
  apply point_ext_rc <;> grind only [rootCast,turn,Point.cmul,scale]

theorem RootIntegral.rootCast {n} (P : Polygon n) (hn : 0<n) (k : Int) :
    RootIntegral P (A359AllOrder.rootCast k) := by
  have nat (x : Nat) : RootIntegral P (A359AllOrder.rootCast (x:Int)) := by
    induction x with
    | zero => exact .zero
    | succ x ih =>
      rw [Int.natCast_succ,rootCast_add]
      exact ih.add (.one P hn)
  cases k with
  | ofNat x => exact nat x
  | negSucc x =>
    change RootIntegral P (A359AllOrder.rootCast (0-(x+1:Nat)))
    rw [rootCast_sub]
    exact .sub .zero (nat (x+1))

theorem RootDivisible.zero {n} (P : Polygon n) (m : Int) :
    RootDivisible P m 𝟘 := ⟨𝟘,.zero,by apply point_ext_rc <;> grind only [scale]⟩

theorem RootDivisible.add {n} {P : Polygon n} {m : Int} {a b : Point R}
    (ha : RootDivisible P m a) (hb : RootDivisible P m b) :
    RootDivisible P m (a +ₚ b) := by
  obtain ⟨p,pi,rfl⟩ := ha
  obtain ⟨q,qi,rfl⟩ := hb
  exact ⟨p +ₚ q,pi.add qi,by apply point_ext_rc <;> grind only [scale,Point.add]⟩

theorem RootDivisible.sub {n} {P : Polygon n} {m : Int} {a b : Point R}
    (ha : RootDivisible P m a) (hb : RootDivisible P m b) :
    RootDivisible P m (a -ₚ b) := by
  obtain ⟨p,pi,rfl⟩ := ha
  obtain ⟨q,qi,rfl⟩ := hb
  exact ⟨p -ₚ q,pi.sub qi,by apply point_ext_rc <;> grind only [scale,Point.sub]⟩

theorem RootDivisible.mul {n} {P : Polygon n} {m : Int} {a b : Point R}
    (ha : RootDivisible P m a) (hb : RootIntegral P b) :
    RootDivisible P m (a *ₚ b) := by
  obtain ⟨p,pi,rfl⟩ := ha
  exact ⟨p *ₚ b,pi.mul hb,root_mul_scale _ _ _⟩

def RootModUnit {n} (P : Polygon n) (m : Int) (p : Point R) : Prop :=
  ∃ q, RootIntegral P q ∧ RootDivisible P m (p *ₚ q -ₚ 𝟙)

theorem RootModUnit.one {n} (P : Polygon n) (hn : 0<n) (m : Int) :
    RootModUnit P m 𝟙 := by
  refine ⟨𝟙,.one P hn,?_⟩
  have h : 𝟙 *ₚ 𝟙 -ₚ 𝟙=𝟘 := by rw [turn_one_right]; apply point_ext_rc <;> grind only [Point.sub,Point.one]
  exact h ▸ RootDivisible.zero P m

theorem RootModUnit.mul {n} {P : Polygon n} {m : Int} {a b : Point R}
    (ha : RootModUnit P m a) (hb : RootModUnit P m b) (bi : RootIntegral P b) :
    RootModUnit P m (a *ₚ b) := by
  obtain ⟨r,ri,hr⟩ := ha
  obtain ⟨s,si,hs⟩ := hb
  refine ⟨r *ₚ s,ri.mul si,?_⟩
  have z := (hr.mul (bi.mul si)).add hs
  have e : (a *ₚ r -ₚ 𝟙) *ₚ (b *ₚ s) +ₚ (b *ₚ s -ₚ 𝟙)=
      a *ₚ b *ₚ (r *ₚ s) -ₚ 𝟙 := by
    apply point_ext_rc <;> grind only [turn,Point.cmul,Point.add,Point.sub,Point.one]
  rwa [e] at z

theorem RootModUnit.not_divisible {n} {P : Polygon n} {m : Int} (hn : 0<n) (hm : 2≤m) {a : Point R}
    (au : RootModUnit P m a) (ad : RootDivisible P m a) : False := by
  obtain ⟨r,ri,ar⟩ := au
  have e := (ad.mul ri).sub ar
  have f : (a *ₚ r) -ₚ (a *ₚ r -ₚ 𝟙)=𝟙 := by
    apply point_ext_rc <;> grind only [Point.sub]
  rw [f] at e
  exact RootDivisible.one_false _ hn _ hm e

theorem oddNumber_rootCast (k : Nat) : oddNumber k=rootCast (k:Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [oddNumber,ih,Int.natCast_succ,rootCast_add]
    rfl

theorem root_geom_eq_zero (u : Point R) (k : Nat) (n : u≠𝟙) (p : u.cpow k=𝟙) :
    oddGeom u k=𝟘 := by
  have nonzero : u -ₚ 𝟙≠𝟘 := by
    intro h
    have x := congrArg Point.x h; have y := congrArg Point.y h
    exact n (by apply point_ext_rc <;> grind only [Point.sub])
  have eq := oddGeom_mul u k
  rw [p] at eq
  have z : 𝟙 -ₚ 𝟙=𝟘 := by apply point_ext_rc <;> grind only [Point.sub,Point.one]
  rw [z] at eq
  exact turn_zero_left_injective _ _ nonzero eq

theorem root_geom_unit_mod {n} {P : Polygon n} {m : Int} (hn : 0<n)
    (u : Point R) (ui : RootIntegral P u) (k : Nat) (nonid : u≠𝟙)
    (pk : u.cpow k=𝟙) (r s : Int) (bez : -(k:Int)*r-1=m*s) :
    RootModUnit P m (u -ₚ 𝟙) := by
  have G := oddGeom_coeff u k
  rw [root_geom_eq_zero u k nonid pk,oddNumber_rootCast] at G
  refine ⟨rootCast r *ₚ oddCoeff u k,(RootIntegral.rootCast P hn r).mul (oddCoeff_int hn ui k),?_⟩
  refine ⟨rootCast s,RootIntegral.rootCast P hn s,?_⟩
  have e : (u -ₚ 𝟙) *ₚ (rootCast r *ₚ oddCoeff u k)=rootCast r *ₚ (𝟘 -ₚ rootCast (k:Int)) := by
    rw [turn_assoc,rootTurn_comm (u -ₚ 𝟙) (rootCast r),←turn_assoc,←G]
  rw [e]
  have eq : rootCast r *ₚ (𝟘 -ₚ rootCast (k:Int)) -ₚ 𝟙=rootCast (-(k:Int)*r-1) := by
    apply point_ext_rc <;> grind only [rootCast,turn,Point.cmul,Point.one,Point.sub]
  rw [eq,bez]
  apply point_ext_rc
  · change (↑(m*s):R)=(m:R)*(s:R)
    exact Ring.intCast_mul _ _
  · change (0:R)=(m:R)*0
    grind only

theorem root_mod_unit_pow_factor {n} {P : Polygon n} {m : Int} {a b : Point R}
    (e : RootModUnit P m (a *ₚ b)) (bi : RootIntegral P b) : RootModUnit P m a := by
  obtain ⟨q,qi,h⟩ := e
  exact ⟨b *ₚ q,bi.mul qi,by rw [turn_assoc];exact h⟩

theorem root_modular_bezout_exclusion {n} (P : Polygon n) {m : Int} (hn : 0<n) (hm : 2≤m)
    {f g A B q : Point R} (fi : RootDivisible P m f) (gi : RootDivisible P m g)
    (ai : RootIntegral P A) (bi : RootIntegral P B) (qu : RootModUnit P m q)
    (eq : RootDivisible P m ((A *ₚ f +ₚ B *ₚ g) -ₚ q)) : False := by
  have f' := fi.mul ai
  have g' := gi.mul bi
  rw [rootTurn_comm f A] at f'
  rw [rootTurn_comm g B] at g'
  have h := (f'.add g').sub eq
  have e : A *ₚ f +ₚ B *ₚ g -ₚ (A *ₚ f +ₚ B *ₚ g -ₚ q)=q := by
    apply point_ext_rc <;> grind only [Point.sub]
  rw [e] at h
  exact qu.not_divisible hn hm h

#print axioms root_geom_unit_mod
#print axioms root_modular_bezout_exclusion
end A359AllOrder
