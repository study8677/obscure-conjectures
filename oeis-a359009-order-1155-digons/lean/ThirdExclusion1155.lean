import ThirdPoly1155

namespace Recovery1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

theorem third_power_negative1155 (A B C : Carrier) (ne : A≠B) (p q : Point R)
    (pq : p≠q) (ap : A.has p) (aq : A.has q) (bp : B.has p) (bq : B.has q)
    (test : ThirdValue1155 (B.center.sub A.center) (C.center.sub A.center) A.rsq B.rsq C.rsq<0) :
    (C.power p<0∧0<C.power q)∨(C.power q<0∧0<C.power p) := by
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
  have Q : C.power p*C.power q<0 := by
    by_cases f : C.power p*C.power q<0
    · exact f
    · have y := mul_nonneg (mul_nonneg bn bn) (show 0≤C.power p*C.power q by grind only)
      change ThirdValue1155 b c A.rsq B.rsq C.rsq<0 at test
      grind only
  by_cases hp : C.power p<0
  · left
    refine ⟨hp,?_⟩
    by_cases h : 0<C.power q
    · exact h
    · have K := mul_nonneg (show 0≤ -C.power p by grind only) (show 0≤ -C.power q by grind only)
      grind only
  · right
    have hq : C.power q<0 := by
      by_cases hq : C.power q<0
      · exact hq
      · have K := mul_nonneg (show 0≤C.power p by grind only) (show 0≤C.power q by grind only)
        grind only
    exact ⟨hq,by grind only⟩

theorem checked_third_exclusion1155 (P : Polygon 1155)
    (H : Covers N1155.seedBox (P.gen.scalePow (N1155.seedScale:R))) (W : ThirdWitness1155)
    (ab : W.a≠W.b) (cd : W.c≠W.d') (xy : W.x≠W.y) (check : W.box.hi<0)
    (S : PlaneSet) (con : Connected S) (reg : ∀ x,S x→regular P.carriers P.marks x)
    (p q : Point R) (pq : p≠q) (pc : BoxClosure S p) (qc : BoxClosure S q) :
    let A := P.chord W.a W.b ab
    let B := P.chord W.c W.d' cd
    A≠B→A.has p→B.has p→A.has q→B.has q→(∀ x,S x→A.has x)→False := by
  dsimp only
  intro ne ap bp aq bq on
  let A := P.chord W.a W.b ab
  let B := P.chord W.c W.d' cd
  let C := P.chord W.x W.y xy
  have s := third_power_negative1155 A B C ne p q pq ap aq bp bq (real_third_box1155 P H W ab cd xy check)
  have AC : A≠C := by
    intro eq
    have pn : A.power p=0 := ap
    rw [←eq,pn] at s
    grind only
  have am : A∈P.carriers := (P.carriers_iff _).mpr ⟨_,_,_,rfl⟩
  have cm : C∈P.carriers := (P.carriers_iff _).mpr ⟨_,_,_,rfl⟩
  rcases s with x|x
  · exact no_regular_connected_set_between_separated_endpoints _ _ A C am cm AC S con on reg p q pc qc x.1 x.2
  · exact no_regular_connected_set_between_separated_endpoints _ _ A C am cm AC S con on reg q p qc pc x.1 x.2

#print axioms checked_third_exclusion1155
end Recovery1155
