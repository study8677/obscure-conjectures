import OddRootParityUnits
import OddTangencyGeometryBridge

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion
local notation "R" => RatCompletion
local notation "𝟙" => (Point.one : Point R)
local notation "𝟘" => (⟨0,0⟩ : Point R)
local infixl:70 " *ₚ " => turn
local infixl:65 " +ₚ " => Point.add
local infixl:65 " -ₚ " => Point.sub

theorem RootIntegral.conj {n} {P : Polygon n} {p : Point R} (h : RootIntegral P p) :
    RootIntegral P (A359AllOrder.conj p) := by
  induction h with
  | zero =>
    have e : A359AllOrder.conj 𝟘=𝟘 := by apply point_ext_rc <;> grind [A359AllOrder.conj]
    exact e ▸ .zero
  | vertex i => rw [P.conj_vert];exact .vertex _
  | @add p q _ _ a b =>
    have e : A359AllOrder.conj (p +ₚ q)=(A359AllOrder.conj p) +ₚ (A359AllOrder.conj q) := by
      apply point_ext_rc <;> grind [A359AllOrder.conj,Point.add]
    rw [e];exact .add a b
  | @sub p q _ _ a b =>
    have e : A359AllOrder.conj (p -ₚ q)=(A359AllOrder.conj p) -ₚ (A359AllOrder.conj q) := by
      apply point_ext_rc <;> grind [A359AllOrder.conj,Point.sub]
    rw [e];exact .sub a b

noncomputable def embedRe (x : R) : Point R := ⟨x,0⟩

theorem root_norm_embed (p : Point R) : embedRe p.normSq=p *ₚ conj p := by
  apply point_ext_rc <;> grind [embedRe,Point.normSq,turn,Point.cmul,conj]

theorem RootIntegral.norm_embed {n} {P : Polygon n} {p : Point R} (h : RootIntegral P p) :
    RootIntegral P (embedRe p.normSq) := root_norm_embed p ▸ h.mul h.conj

theorem RootIntegral.double {n} {P : Polygon n} {p : Point R} (h : RootIntegral P p) :
    RootIntegral P (scale 2 p) := by
  have e : p +ₚ p=scale 2 p := by apply point_ext_rc <;> grind [Point.add,scale]
  exact e ▸ h.add h

theorem RootEven.square_add_double {n} {P : Polygon n} {m d : Point R}
    (ms : RootEven P (m *ₚ m)) (mi : RootIntegral P m) (di : RootIntegral P d) :
    RootEven P ((m +ₚ scale 2 d) *ₚ (m +ₚ scale 2 d)) := by
  have e : (m +ₚ scale 2 d) *ₚ (m +ₚ scale 2 d)=
      m *ₚ m +ₚ scale 2 (scale 2 (m *ₚ d +ₚ d *ₚ d)) := by
    apply point_ext_rc <;> grind [Point.add,turn,Point.cmul,scale]
  rw [e]
  exact ms.add ⟨_,((mi.mul di).add (di.mul di)).double,rfl⟩

noncomputable def chordABQ (a b c d : Point R) : R :=
  (a -ₚ b).normSq + (c -ₚ d).normSq -
    ((a +ₚ b) -ₚ (c +ₚ d)).normSq

noncomputable def crossCorr (a b c d : Point R) : Point R :=
  a *ₚ conj b +ₚ b *ₚ conj a +ₚ c *ₚ conj d +ₚ d *ₚ conj c

theorem chordABQ_expanded (a b c d : Point R) :
    embedRe (chordABQ a b c d) =
      ((a +ₚ b) *ₚ (conj c +ₚ conj d) +ₚ (c +ₚ d) *ₚ (conj a +ₚ conj b))
        -ₚ scale 2 (crossCorr a b c d) := by
  apply point_ext_rc <;>
    grind [embedRe,chordABQ,crossCorr,conj,Point.add,Point.sub,Point.normSq,turn,Point.cmul,scale]

theorem pair_product_conj_cancel (a b : Point R) (ha : a.normSq=1) (hb : b.normSq=1) :
    (a *ₚ b) *ₚ (conj a +ₚ conj b)=a +ₚ b := by
  rw [turn_distrib_add]
  have aa := turn_conj_unit a ha
  have bb := turn_conj_unit b hb
  have e₁ : a *ₚ b *ₚ conj a=b := by
    rw [rootTurn_comm a b,←turn_assoc,rootTurn_comm a (conj a),aa,turn_one_right]
  have e₂ : a *ₚ b *ₚ conj b=a := by
    rw [←turn_assoc,rootTurn_comm b (conj b),bb,turn_one_right]
  rw [e₁,e₂]
  apply point_ext_rc <;> grind [Point.add]

theorem point_quad_scaled_cancel (a b c d : Point R) (ha : a.normSq=1) (hb : b.normSq=1)
    (hc : c.normSq=1) (hd : d.normSq=1) :
    let t := (a *ₚ b) *ₚ (c *ₚ d)
    let l := (a +ₚ b) *ₚ (c +ₚ d) *ₚ (a *ₚ b +ₚ c *ₚ d)
    t *ₚ embedRe (chordABQ a b c d)=l -ₚ scale 2 (t *ₚ crossCorr a b c d) := by
  let ab := a *ₚ b
  let cd := c *ₚ d
  let t := ab *ₚ cd
  have er := pair_product_conj_cancel a b ha hb
  have es := pair_product_conj_cancel c d hc hd
  change ab *ₚ (conj a +ₚ conj b)=_ at er
  change cd *ₚ (conj c +ₚ conj d)=_ at es
  change t *ₚ embedRe (chordABQ a b c d)=_
  rw [chordABQ_expanded,turn_distrib_sub,turn_distrib_add]
  have lhs : t *ₚ ((a +ₚ b) *ₚ (conj c +ₚ conj d))=ab *ₚ ((a +ₚ b) *ₚ (c +ₚ d)) := by
    calc
      _ = ab *ₚ ((a +ₚ b) *ₚ (cd *ₚ (conj c +ₚ conj d))) := by
        unfold t
        apply point_ext_rc <;> grind [Point.add,turn,Point.cmul,conj]
      _ = _ := by rw [es]
  have rhs : t *ₚ ((c +ₚ d) *ₚ (conj a +ₚ conj b))=cd *ₚ ((a +ₚ b) *ₚ (c +ₚ d)) := by
    calc
      _ = cd *ₚ ((ab *ₚ (conj a +ₚ conj b)) *ₚ (c +ₚ d)) := by
        unfold t
        apply point_ext_rc <;> grind [Point.add,turn,Point.cmul,conj]
      _ = _ := by rw [er]
  rw [lhs,rhs,rootTurn_comm t (scale 2 _),root_mul_scale,rootTurn_comm (crossCorr _ _ _ _) t]
  have e := turn_distrib_add ((a +ₚ b) *ₚ (c +ₚ d)) ab cd
  rw [e,rootTurn_comm ((a +ₚ b) *ₚ (c +ₚ d)) ab,rootTurn_comm ((a +ₚ b) *ₚ (c +ₚ d)) cd]

theorem Polygon.tangency_same_product {n} (P : Polygon n) (odd : n%2=1)
    (i j k l : Fin n) (ij : i≠j) (kl : k≠l)
    (tangent : tangencyGap (P.chord i j ij) (P.chord k l kl)=0) :
    P.vert i *ₚ P.vert j=P.vert k *ₚ P.vert l := by
  let a := P.vert i
  let b := P.vert j
  let c := P.vert k
  let d := P.vert l
  let t := (a *ₚ b) *ₚ (c *ₚ d)
  let Q := embedRe (chordABQ a b c d)
  let M' := t *ₚ Q
  let D' := t *ₚ crossCorr a b c d
  let L' := (a +ₚ b) *ₚ (c +ₚ d) *ₚ (a *ₚ b +ₚ c *ₚ d)
  have ai : RootIntegral P a := .vertex _
  have bi : RootIntegral P b := .vertex _
  have ci : RootIntegral P c := .vertex _
  have di : RootIntegral P d := .vertex _
  have ti : RootIntegral P t := (ai.mul bi).mul (ci.mul di)
  change 4*(a -ₚ b).normSq*(c -ₚ d).normSq -
    chordABQ a b c d * chordABQ a b c d=0 at tangent
  have QI : RootIntegral P Q := by
    have z := ((ai.sub bi).norm_embed.add (ci.sub di).norm_embed).sub
      (((ai.add bi).sub (ci.add di)).norm_embed)
    have e : ((embedRe (a -ₚ b).normSq +ₚ embedRe (c -ₚ d).normSq) -ₚ
        embedRe ((a +ₚ b) -ₚ (c +ₚ d)).normSq)=Q := by
      apply point_ext_rc <;> grind [embedRe,chordABQ,Point.add,Point.sub]
    exact e ▸ z
  have DI : RootIntegral P D' := ti.mul
    ((((ai.mul bi.conj).add (bi.mul ai.conj)).add (ci.mul di.conj)).add (di.mul ci.conj))
  have QS : RootEven P (Q *ₚ Q) := by
    refine ⟨scale 2 ((embedRe (a -ₚ b).normSq) *ₚ (embedRe (c -ₚ d).normSq)),
      ((ai.sub bi).norm_embed.mul (ci.sub di).norm_embed).double,?_⟩
    apply point_ext_rc
    · dsimp [Q,embedRe,turn,Point.cmul,scale]
      grind only
    · dsimp [Q,embedRe,turn,Point.cmul,scale]
      grind only
  have MS : RootEven P (M' *ₚ M') := by
    have e : M' *ₚ M'=(Q *ₚ Q) *ₚ (t *ₚ t) := by
      dsimp only [M']
      apply point_ext_rc <;> grind [turn,Point.cmul]
    rw [e]
    exact QS.mul (ti.mul ti)
  have E : M'=L' -ₚ scale 2 D' := point_quad_scaled_cancel a b c d
    (P.vert_unit i) (P.vert_unit j) (P.vert_unit k) (P.vert_unit l)
  have E' : M' +ₚ scale 2 D'=L' := by
    rw [E]
    apply point_ext_rc <;> grind [Point.add,Point.sub]
  have LS := MS.square_add_double (ti.mul QI) DI
  rw [E'] at LS
  apply Classical.byContradiction
  intro ne
  have idx : shifted i j≠shifted k l := by
    intro z
    apply ne
    rw [←P.shift_vert,←P.shift_vert,z]
  have ur := P.root_sum_unit odd (shifted i j) (shifted k l) idx
  rw [P.shift_vert,P.shift_vert] at ur
  have lu : RootParityUnit P L' :=
    ((P.root_sum_unit odd i j ij).mul (P.root_sum_unit odd k l kl) (ci.add di)).mul
      ur ((ai.mul bi).add (ci.mul di))
  have li : RootIntegral P L' := ((ai.add bi).mul (ci.add di)).mul ((ai.mul bi).add (ci.mul di))
  exact (lu.mul lu li).not_even (Nat.zero_lt_of_lt i.isLt) LS

#print axioms Polygon.tangency_same_product
end A359AllOrder
