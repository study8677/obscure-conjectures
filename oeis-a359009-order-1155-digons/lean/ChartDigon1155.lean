import ChartModel1155

namespace N1155
open A359AllOrder IntCap AwgnCompletion Lean.Grind A359Topology
local notation "R" => RatCompletion
local notation "Iso" => A359AllOrder.AffineHomeo
set_option maxRecDepth 1000000
set_option maxHeartbeats 3500000

theorem edge_chart_equivalence1155 (T : Iso) (G E : PlaneSet) :
    ConnectedEdgeOf G E ↔ boundaryEdgeOf (T.image G) (T.image E) := by
  constructor
  · rintro ⟨a,ha,X⟩
    refine ⟨T.to a,(T.image_at G a).mpr ha,?_⟩
    intro q
    exact ((X (T.inv q)).trans (T.component_iff G a (T.inv q)).symm).trans (by rw [T.ti])
  · rintro ⟨a,ha,X⟩
    refine ⟨T.inv a,ha,?_⟩
    intro q
    have w := X (T.to q)
    rw [T.image_at] at w
    have k := (T.component_iff G (T.inv a) q)
    rw [T.ti] at k
    exact w.trans k

theorem physical_digon_from_chart1155 (P : Polygon 1155) (n : (frame P.gen).normSq≠0)
    (F : PlaneSet) (D : GraphDigon P.gen F) :
    let T := chartToPhysical1155 P.gen n
    ∃ w,away P.carriers w ∧ T.image F=ConnectedComponent (away P.carriers) w ∧
      twoBoundaryEdges (regularBoundary P.carriers P.marks w) := by
  let T := chartToPhysical1155 P.gen n
  obtain ⟨⟨⟨a,ha,A⟩,_⟩,E,G,neq,e,ef,g,gf,only⟩ := D
  obtain ⟨aw,reg⟩ := chart_to_physical_sets1155 P n
  have aa : away P.carriers (T.to a) := aw ▸ (T.image_at (GraphAway P.gen) a).mpr ha
  have FE : T.image F=ConnectedComponent (away P.carriers) (T.to a) := by
    funext q
    apply propext
    change F (T.inv q) ↔ _
    have h := T.component_iff (GraphAway P.gen) a (T.inv q)
    rw [aw,T.ti] at h
    exact (A _).trans h.symm
  have fwd (S : PlaneSet) (h : ∀ p,S p→FrontierOf F p) :
      ∀ q,T.image S q→onFrontier (ConnectedComponent (away P.carriers) (T.to a)) q := by
    intro q sq
    have j := (T.frontier_image F (T.inv q)).mpr (h _ sq)
    rwa [FE,T.ti] at j
  have ec := (edge_chart_equivalence1155 T _ E).mp e
  have gc := (edge_chart_equivalence1155 T _ G).mp g
  rw [reg] at ec gc
  have uniq (Z : PlaneSet) (z : boundaryEdgeOf (regular P.carriers P.marks) Z)
      (zf : ∀ p,Z p→onFrontier (ConnectedComponent (away P.carriers) (T.to a)) p) :
      Z=T.image E∨Z=T.image G := by
    let U := T.symm.image Z
    have E0 : T.image U=Z := T.symm.undo Z
    have edge : ConnectedEdgeOf (GraphRegular P.gen) U := by
      apply (edge_chart_equivalence1155 T _ U).mpr
      rwa [reg,E0]
    have front (p : Point R) (hp : U p) : FrontierOf F p := by
      apply (T.frontier_image F p).mp
      rw [FE]
      exact zf _ hp
    rcases only U edge front with eq|eq
    · exact Or.inl (E0.symm.trans (congrArg T.image eq))
    · exact Or.inr (E0.symm.trans (congrArg T.image eq))
  have toBoundary (Z : PlaneSet) (z : boundaryEdgeOf (regular P.carriers P.marks) Z)
      (zF : ∀ p,Z p→onFrontier (ConnectedComponent (away P.carriers) (T.to a)) p) :
      boundaryEdgeOf (regularBoundary P.carriers P.marks (T.to a)) Z := by
    obtain ⟨v,vr,K⟩ := z
    have vv := (K v).mpr (component_own_point _ _ vr)
    refine ⟨v,⟨vr,zF v vv⟩,?_⟩
    intro p
    constructor
    · intro zp
      obtain ⟨Ks,con,sub,hv,hp⟩ := (K p).mp zp
      refine ⟨Ks,con,fun w hw=>⟨sub w hw,zF w ?_⟩,hv,hp⟩
      exact (K w).mpr ⟨Ks,con,sub,hv,hw⟩
    · rintro ⟨Ks,con,sub,hv,hp⟩
      exact (K p).mpr ⟨Ks,con,fun w hw=>(sub w hw).1,hv,hp⟩
  refine ⟨T.to a,aa,FE,T.image E,T.image G,T.image_neq _ _ neq,toBoundary _ ec (fwd _ ef),
    toBoundary _ gc (fwd _ gf),?_⟩
  intro Z z
  obtain ⟨x,hx,Eq⟩ := edge_of_boundary_is_regular_component1155 _ _ _ Z z
  apply uniq Z
  · exact ⟨x,hx.1,fun p=>by rw [Eq]⟩
  · intro y hy
    rw [Eq] at hy
    exact regular_component_stays_front1155 _ _ _ _ _ hy hx.2

structure ChartPairCorners1155 (a : Point R) (F : PlaneSet) (A B : Nat×Nat) where
  labelA : IsLabel A.1 A.2
  labelB : IsLabel B.1 B.2
  distinct : chartPower a A.1 A.2 ≠ chartPower a B.1 B.2
  leftEdge : PlaneSet
  rightEdge : PlaneSet
  leftConn : Connected leftEdge
  rightConn : Connected rightEdge
  leftReg : ∀ z,leftEdge z→GraphRegular a z
  rightReg : ∀ z,rightEdge z→GraphRegular a z
  leftOn : ∀ z,leftEdge z→chartPower a A.1 A.2 z=0
  rightOn : ∀ z,rightEdge z→chartPower a B.1 B.2 z=0
  leftFront : ∀ z,leftEdge z→FrontierOf F z
  rightFront : ∀ z,rightEdge z→FrontierOf F z
  p : Point R
  q : Point R
  pq : p≠q
  pA : chartPower a A.1 A.2 p=0
  qA : chartPower a A.1 A.2 q=0
  pB : chartPower a B.1 B.2 p=0
  qB : chartPower a B.1 B.2 q=0
  pL : BoxClosure leftEdge p
  qL : BoxClosure leftEdge q
  pR : BoxClosure rightEdge p
  qR : BoxClosure rightEdge q

def ChartPairCorners1155.swap {a : Point R} {F : PlaneSet} {A B : Nat×Nat}
    (S : ChartPairCorners1155 a F A B) : ChartPairCorners1155 a F B A :=
  ⟨S.labelB,S.labelA,Ne.symm S.distinct,S.rightEdge,S.leftEdge,S.rightConn,S.leftConn,
    S.rightReg,S.leftReg,S.rightOn,S.leftOn,S.rightFront,S.leftFront,
    S.p,S.q,S.pq,S.pB,S.qB,S.pA,S.qA,S.pR,S.qR,S.pL,S.qL⟩

theorem graphDigon_chart_corners_1155 (P : Polygon 1155) (n : (frame P.gen).normSq≠0)
    (F : PlaneSet) (D : GraphDigon P.gen F) :
    ∃ A B, Nonempty (ChartPairCorners1155 P.gen F A B) := by
  let T := chartToPhysical1155 P.gen n
  obtain ⟨w,wa,FE,two⟩ := physical_digon_from_chart1155 P n F D
  change T.image F=_ at FE
  obtain ⟨A,B,u,v,x,y,aM,bM,ne,uR,vR,uA,vB,xy,xA,yA,xB,yB,H⟩ :=
    certified_physical_digon_corners1155 P w wa two
  obtain ⟨i,j,l,rfl⟩ := carrier_has_label1155 P A aM
  obtain ⟨k,l',m,rfl⟩ := carrier_has_label1155 P B bM
  let G := regular P.carriers P.marks
  let L := ConnectedComponent G u
  let M := ConnectedComponent G v
  obtain ⟨lx,ly,mx,my,lf,mf⟩ := H
  have corr (p : Point R) : chartBack P.gen (T.inv p)=p := T.ti p
  have power (p : Point R) (r s : Nat) (b : IsLabel r s)
      (h : (labeledCarrier1155 P r s b).has p) : chartPower P.gen r s (T.inv p)=0 := by
    rw [←labelCarrier_chartPower_recovered1155 P r s b,corr]
    exact h
  have front (E : PlaneSet) (J : ∀ p,E p→onFrontier (ConnectedComponent (away P.carriers) w) p)
      (z : Point R) (hz : T.symm.image E z) : FrontierOf F z := by
    apply (T.frontier_image F z).mp
    rw [FE]
    exact J _ hz
  refine ⟨(i,j),(k,l'),⟨{
    labelA := l, labelB := m, distinct := fun h=>ne (labelCarrier_inj_chartPower1155 P n l m h)
    leftEdge := T.symm.image L, rightEdge := T.symm.image M
    leftConn := T.symm.connected_image L (component_connected G u)
    rightConn := T.symm.connected_image M (component_connected G v)
    leftReg := ?_, rightReg := ?_, leftOn := ?_, rightOn := ?_
    leftFront := front L lf, rightFront := front M mf
    p := T.inv x, q := T.inv y, pq := fun eq=>xy ((T.ti x).symm.trans ((congrArg T.to eq).trans (T.ti y)))
    pA := power x i j l xA, qA := power y i j l yA
    pB := power x k l' m xB, qB := power y k l' m yB
    pL := T.symm.closure_image L x lx, qL := T.symm.closure_image L y ly
    pR := T.symm.closure_image M x mx, qR := T.symm.closure_image M y my }⟩⟩
  · intro z hz
    exact (chart_regular_recovered1155 P n z).mpr (in_component_in_set hz)
  · intro z hz
    exact (chart_regular_recovered1155 P n z).mpr (in_component_in_set hz)
  · intro z hz
    change (labeledCarrier1155 P i j l).has (chartBack P.gen z)
    exact carrier_constant_on_regular_component _ _ G (fun _ h=>h) _ aM _ _ hz uA
  · intro z hz
    change (labeledCarrier1155 P k l' m).has (chartBack P.gen z)
    exact carrier_constant_on_regular_component _ _ G (fun _ h=>h) _ bM _ _ hz vB

#print axioms graphDigon_chart_corners_1155
end N1155
