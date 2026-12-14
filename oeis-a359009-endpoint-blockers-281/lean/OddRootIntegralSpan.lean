import OddRootNoHalf
import AllOrderDigonAffine

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion

inductive RootIntegral {n : Nat} (P : Polygon n) : Point R→Prop
  | zero : RootIntegral P ⟨0,0⟩
  | vertex (i : Fin n) : RootIntegral P (P.vert i)
  | add {p q} : RootIntegral P p→RootIntegral P q→RootIntegral P (p.add q)
  | sub {p q} : RootIntegral P p→RootIntegral P q→RootIntegral P (p.sub q)

theorem RootIntegral.one {n} (P : Polygon n) (hn : 0<n) : RootIntegral P Point.one :=
  RootIntegral.vertex ⟨0,hn⟩

theorem rootTurn_comm (p q : Point R) : turn p q=turn q p := by
  apply point_ext_rc <;> grind [turn,Point.cmul]

theorem turn_distrib_add (p q u : Point R) : turn p (q.add u)=(turn p q).add (turn p u) := by
  apply point_ext_rc <;> grind [turn,Point.cmul,Point.add]

theorem turn_distrib_sub (p q u : Point R) : turn p (q.sub u)=(turn p q).sub (turn p u) := by
  apply point_ext_rc <;> grind [turn,Point.cmul,Point.sub]

theorem RootIntegral.vertex_mul {n} {P : Polygon n} {p : Point R} (hp : RootIntegral P p)
    (i : Fin n) : RootIntegral P (turn (P.vert i) p) := by
  induction hp with
  | zero => rw [turn_keeps_origin];exact .zero
  | vertex j => rw [←P.shift_vert];exact .vertex (shifted i j)
  | add _ _ a b => rw [turn_distrib_add];exact .add a b
  | sub _ _ a b => rw [turn_distrib_sub];exact .sub a b

theorem RootIntegral.mul {n} {P : Polygon n} {p q : Point R}
    (hp : RootIntegral P p) (hq : RootIntegral P q) : RootIntegral P (turn p q) := by
  induction hq with
  | zero => rw [turn_keeps_origin];exact .zero
  | vertex j => rw [rootTurn_comm];exact hp.vertex_mul j
  | add _ _ a b => rw [turn_distrib_add];exact .add a b
  | sub _ _ a b => rw [turn_distrib_sub];exact .sub a b

theorem oddFinSum_sub {n} (f g : Fin n→R) :
    oddFinSum n f-oddFinSum n g=oddFinSum n (fun j=>f j-g j) := by
  have h := oddFinSum_submul 1 1 f g
  have e : 1*oddFinSum n f-1*oddFinSum n g=oddFinSum n f-oddFinSum n g := by grind
  rw [e] at h
  exact h.trans (oddFinSum_congr (fun _=>by grind))

theorem RootIntegral.coeff {n} {P : Polygon n} {p : Point R} (hp : RootIntegral P p) :
    ∃ c : Fin n→Int, oddFinSum n (fun j=>(c j:R)*(P.vert j).x)=p.x ∧
      oddFinSum n (fun j=>(c j:R)*(P.vert j).y)=p.y := by
  have delta (i : Fin n) (f : Fin n→R) :
      oddFinSum n (fun j=>((if i=j then 1 else 0 : Int):R)*f j)=f i := by
    rw [←oddFinSum_single i f]
    apply oddFinSum_congr
    intro j
    by_cases h : i=j <;> simp [h,Ring.intCast_zero,Ring.intCast_one] <;> grind
  have plus (c d : Fin n→Int) (f : Fin n→R) :
      oddFinSum n (fun j=>((c j+d j : Int):R)*f j)=
        oddFinSum n (fun j=>(c j:R)*f j)+oddFinSum n (fun j=>(d j:R)*f j) := by
    rw [oddFinSum_add]
    exact oddFinSum_congr (fun _=>by grind)
  have minus (c d : Fin n→Int) (f : Fin n→R) :
      oddFinSum n (fun j=>((c j-d j : Int):R)*f j)=
        oddFinSum n (fun j=>(c j:R)*f j)-oddFinSum n (fun j=>(d j:R)*f j) := by
    rw [oddFinSum_sub]
    exact oddFinSum_congr (fun _=>by grind)
  induction hp with
  | zero =>
    let z : Fin n→Int := fun _=>0
    exact ⟨z,oddFinSum_zero _ (fun _=>by dsimp [z];grind),
      oddFinSum_zero _ (fun _=>by dsimp [z];grind)⟩
  | vertex i =>
    exact ⟨fun j=>if i=j then 1 else 0,delta i _,delta i _⟩
  | @add p q hp hq ihp ihq =>
    obtain ⟨c,hcx,hcy⟩ := ihp
    obtain ⟨d,hdx,hdy⟩ := ihq
    exact ⟨fun j=>c j+d j,by rw [plus,hcx,hdx];rfl,by rw [plus,hcy,hdy];rfl⟩
  | @sub p q hp hq ihp ihq =>
    obtain ⟨c,hcx,hcy⟩ := ihp
    obtain ⟨d,hdx,hdy⟩ := ihq
    exact ⟨fun j=>c j-d j,by rw [minus,hcx,hdx];rfl,by rw [minus,hcy,hdy];rfl⟩

def RootEven {n : Nat} (P : Polygon n) (p : Point R) : Prop :=
  ∃ q, RootIntegral P q ∧ p=scale 2 q

theorem RootEven.one_false {n} (P : Polygon n) (hn : 0<n) : ¬RootEven P Point.one := by
  rintro ⟨q,h,e⟩
  obtain ⟨c,cx,cy⟩ := h.coeff
  have x := congrArg Point.x e
  have y := congrArg Point.y e
  change (1:R)=2*q.x at x
  change (0:R)=2*q.y at y
  exact P.no_half_root_integer hn c (by rw [cy];grind) (by rw [cx];grind)

#print axioms RootIntegral.mul
#print axioms RootEven.one_false
end A359AllOrder
