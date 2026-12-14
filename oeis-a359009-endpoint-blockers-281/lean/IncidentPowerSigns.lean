import GenericResidualChecks

namespace GeneralOddShell
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder Recovery1155
local notation "R" => RatCompletion
attribute [local instance] Ring.intCast
set_option maxRecDepth 1000000
set_option maxHeartbeats 12000000

theorem generic_real_third_box_pos {n : Nat} (P : Polygon n)
    (S : Int) (hS : 0<S) (T : Fin n→V) (CV : ∀ i,Covers (T i) ((P.vert i).scalePow (S:R)))
    (W : ThirdRow n) (ab : W.pair.a≠W.pair.b) (cd : W.pair.c≠W.pair.d) (xy : W.x≠W.y)
    (check : 0<(W.box T).lo) :
    let A := P.chord W.pair.a W.pair.b ab
    let B := P.chord W.pair.c W.pair.d cd
    let C := P.chord W.x W.y xy
    0<ThirdValue1155 (B.center.sub A.center) (C.center.sub A.center) A.rsq B.rsq C.rsq := by
  let a := P.vert W.pair.a
  let b := P.vert W.pair.b
  let c := P.vert W.pair.c
  let d := P.vert W.pair.d
  let x := P.vert W.x
  let y := P.vert W.y
  let h := (S:R)
  have hp : 0<h := pos_intCast_of_pos _ hS
  have h2 := mul_pos hp hp
  have h4 : 0<h*h*h*h := mul_pos (mul_pos h2 hp) hp
  have h8 := mul_pos h4 h4
  have Z := third_box_sound1155
    (V.sub_sound (V.add_sound (CV W.pair.c) (CV W.pair.d)) (V.add_sound (CV W.pair.a) (CV W.pair.b)))
    (V.sub_sound (V.add_sound (CV W.x) (CV W.y)) (V.add_sound (CV W.pair.a) (CV W.pair.b)))
    (V.normSq_sound (V.sub_sound (CV W.pair.a) (CV W.pair.b)))
    (V.normSq_sound (V.sub_sound (CV W.pair.c) (CV W.pair.d)))
    (V.normSq_sound (V.sub_sound (CV W.x) (CV W.y)))
  have va (v w : Point R) : (v.scalePow h).add (w.scalePow h)=(v.add w).scalePow h := by
    apply point_ext_rc <;> simp only [Point.add,Point.scalePow] <;> grind only
  have vs (v w : Point R) : (v.scalePow h).sub (w.scalePow h)=(v.sub w).scalePow h := by
    apply point_ext_rc <;> simp only [Point.sub,Point.scalePow] <;> grind only
  have vn (v : Point R) : (v.scalePow h).normSq=h*h*v.normSq := by
    simp only [Point.normSq,Point.scalePow];grind only
  change Contains (W.box T) (ThirdValue1155
    (((c.scalePow h).add (d.scalePow h)).sub ((a.scalePow h).add (b.scalePow h)))
    (((x.scalePow h).add (y.scalePow h)).sub ((a.scalePow h).add (b.scalePow h)))
    (((a.scalePow h).sub (b.scalePow h)).normSq)
    (((c.scalePow h).sub (d.scalePow h)).normSq)
    (((x.scalePow h).sub (y.scalePow h)).normSq)) at Z
  simp only [va,vs,vn,third_homogeneous1155] at Z
  let Q := ThirdValue1155 ((c.add d).sub (a.add b)) ((x.add y).sub (a.add b))
    (a.sub b).normSq (c.sub d).normSq (x.sub y).normSq
  change 0<Q
  have B : ((W.box T).lo:R)≤(h*h*h*h)*(h*h*h*h)*Q := Z.1
  have N : 0<((W.box T).lo:R) := pos_intCast_of_pos _ check
  by_cases f : 0<Q
  · exact f
  · have nonpos := mul_nonneg (show 0≤(h*h*h*h)*(h*h*h*h) by grind) (show 0≤-Q by grind)
    grind only

theorem third_power_positive1155 (A B C : Carrier) (ne : A≠B) (p q : Point R)
    (pq : p≠q) (ap : A.has p) (aq : A.has q) (bp : B.has p) (bq : B.has q)
    (test : 0<ThirdValue1155 (B.center.sub A.center) (C.center.sub A.center) A.rsq B.rsq C.rsq) :
    0<C.power p*C.power q := by
  let b := B.center.sub A.center
  let c := C.center.sub A.center
  let u := p.sub A.center
  let v := q.sub A.center
  have D0 : b.normSq≠0 := by
    intro D
    have eq : A.center=B.center := by
      apply point_ext_rc
      · by_cases h : A.center.x=B.center.x
        · exact h
        · have h' : b.x≠0 := by dsimp [b];simp only [Point.sub];grind only
          have z := norm_positive_of_nonzero_coord b (Or.inl h')
          grind only
      · by_cases h : A.center.y=B.center.y
        · exact h
        · have h' : b.y≠0 := by dsimp [b];simp only [Point.sub];grind only
          have z := norm_positive_of_nonzero_coord b (Or.inr h')
          grind only
    have r : A.rsq=B.rsq := by unfold Carrier.has Carrier.power circlePower at ap bp;rw [eq] at ap;grind only
    exact ne (Carrier.ext_fields eq r)
  have uv : u≠v := by
    intro e
    apply pq
    have x := congrArg Point.x e
    have y := congrArg Point.y e
    dsimp [u,v] at x y
    simp only [Point.sub] at x y
    exact point_ext_rc _ _ (by grind only) (by grind only)
  have shift (x k : Point R) : (x.sub A.center).sub (k.sub A.center)=x.sub k := by
    apply point_ext_rc <;> simp only [Point.sub] <;> grind only
  have a₁ : u.normSq=A.rsq := by change u.normSq-A.rsq=0 at ap;grind only
  have a₂ : v.normSq=A.rsq := by change v.normSq-A.rsq=0 at aq;grind only
  have b₁ : (u.sub b).normSq=B.rsq := by dsimp [u,b];rw [shift];unfold Carrier.has Carrier.power circlePower at bp;grind only
  have b₂ : (v.sub b).normSq=B.rsq := by dsimp [v,b];rw [shift];unfold Carrier.has Carrier.power circlePower at bq;grind only
  have J := cross_power_product1155 b c u v A.rsq B.rsq C.rsq D0 uv a₁ a₂ b₁ b₂
  change (b.normSq*((u.sub c).normSq-C.rsq))*(b.normSq*((v.sub c).normSq-C.rsq)) =
    ThirdValue1155 b c A.rsq B.rsq C.rsq at J
  have p0 : u.sub c=p.sub C.center := shift p C.center
  have q0 : v.sub c=q.sub C.center := shift q C.center
  rw [p0,q0] at J
  change (b.normSq*C.power p)*(b.normSq*C.power q)=_ at J
  have bn := normSq_nonneg b
  have bt : 0<b.normSq := by grind only
  by_cases f : 0<C.power p*C.power q
  · exact f
  · have nonpos := mul_nonneg (mul_nonneg bn bn) (show 0≤ -(C.power p*C.power q) by grind only)
    change 0<ThirdValue1155 b c A.rsq B.rsq C.rsq at test
    grind only

theorem generic_disc_box_pos {n : Nat} (P : Polygon n)
    (S : Int) (T : Fin n→V) (CV : ∀ i,Covers (T i) ((P.vert i).scalePow (S:R)))
    (W : ResidualPair n) (ab : W.a≠W.b) (cd : W.c≠W.d)
    (ck : 0<(W.discBox T).lo) :
    0 < circleDisc (P.chord W.a W.b ab) (P.chord W.c W.d cd) := by
  let a := P.vert W.a
  let b := P.vert W.b
  let c := P.vert W.c
  let d := P.vert W.d
  let h := (S:R)
  let A := P.chord W.a W.b ab
  let B := P.chord W.c W.d cd
  have Z := oddGridDiscBox_sound (CV W.a) (CV W.b) (CV W.c) (CV W.d)
  have va (v w : Point R) : (v.scalePow h).add (w.scalePow h)=(v.add w).scalePow h := by
    apply point_ext_rc <;> simp only [Point.add,Point.scalePow] <;> grind only
  have vs (v w : Point R) : (v.scalePow h).sub (w.scalePow h)=(v.sub w).scalePow h := by
    apply point_ext_rc <;> simp only [Point.sub,Point.scalePow] <;> grind only
  have vn (v : Point R) : (v.scalePow h).normSq=h*h*v.normSq := by
    simp only [Point.normSq,Point.scalePow];grind only
  change Contains (W.discBox T)
    (4*(((a.scalePow h).sub (b.scalePow h)).normSq*((c.scalePow h).sub (d.scalePow h)).normSq)-
      ((((a.scalePow h).sub (b.scalePow h)).normSq+((c.scalePow h).sub (d.scalePow h)).normSq-
        (((a.scalePow h).add (b.scalePow h)).sub ((c.scalePow h).add (d.scalePow h))).normSq)*
       (((a.scalePow h).sub (b.scalePow h)).normSq+((c.scalePow h).sub (d.scalePow h)).normSq-
        (((a.scalePow h).add (b.scalePow h)).sub ((c.scalePow h).add (d.scalePow h))).normSq))) at Z
  simp only [va,vs,vn] at Z
  change Contains (W.discBox T)
    (4*((h*h*A.rsq)*(h*h*B.rsq))-
      (h*h*A.rsq+h*h*B.rsq-h*h*(A.center.sub B.center).normSq)*
      (h*h*A.rsq+h*h*B.rsq-h*h*(A.center.sub B.center).normSq)) at Z
  have Eq : 4*((h*h*A.rsq)*(h*h*B.rsq))-
      (h*h*A.rsq+h*h*B.rsq-h*h*(A.center.sub B.center).normSq)*
      (h*h*A.rsq+h*h*B.rsq-h*h*(A.center.sub B.center).normSq) =
      (h*h)*(h*h)*circleDisc A B := by unfold circleDisc;grind only
  rw [Eq] at Z
  change 0 < circleDisc A B
  have lower := Z.1
  have pos : 0<((W.discBox T).lo:R) := pos_intCast_of_pos _ ck
  by_cases c : 0 < circleDisc A B
  · exact c
  · have n := mul_nonneg (zsq_nonneg (h*h)) (show 0≤-circleDisc A B by grind only)
    grind only

end GeneralOddShell
