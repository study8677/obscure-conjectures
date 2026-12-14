import OddDualAnchorGrid
import CircleGridOppositeSigns
namespace A359AllOrder
open IntCap Lean.Grind Lean.Grind.OrderedRing AwgnCompletion A359Topology
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion

def gridBoxConj (V : IntCap.V) : IntCap.V := ⟨V.x,V.y.neg⟩

def witnessGridScale1155 (t : Int) (V : IntCap.V) : IntCap.V :=
  ⟨(⟨t,t⟩ : I).mul V.x,(⟨t,t⟩ : I).mul V.y⟩

theorem witnessGridScale1155_sound (t : Int) {V : IntCap.V} {p : Point R} (h : Covers V p) :
    Covers (witnessGridScale1155 t V) (p.scalePow (t:R)) := by
  have tr : Contains (⟨t,t⟩ : I) (t:R) := ⟨by grind,by grind⟩
  exact ⟨I.mul_sound tr h.1,I.mul_sound tr h.2⟩

theorem gridBoxConj_sound {V : IntCap.V} {p : Point R} (h : Covers V p) :
    Covers (gridBoxConj V) (conj p) := ⟨h.1,I.neg_sound h.2⟩

def oddGridFootBox (D : Int) (a b e : IntCap.V) : IntCap.V :=
  (witnessGridScale1155 (D*D) (a.add b)).sub ((gridBoxConj (a.sub b)).cmul (b.cmul e))

def oddGridPowerBox (D : Int) (a b e c d : IntCap.V) : I :=
  ((oddGridFootBox D a b e).sub (witnessGridScale1155 (D*D) (c.add d))).normSq.sub
    (witnessGridScale1155 (D*D) (c.sub d)).normSq

theorem scaledGridFoot_coord (s : R) (a b e : Point R) :
    (((a.scalePow s).add (b.scalePow s)).scalePow (s*s)).sub
      (turn (conj ((a.scalePow s).sub (b.scalePow s))) (turn (b.scalePow s) (e.scalePow s))) =
    (diameterGridFoot a b e).scalePow (s*s*s) := by
  apply point_ext_rc <;>
    simp only [Point.scalePow,Point.add,Point.sub,turn,Point.cmul,diameterGridFoot,conj] <;> grind only

theorem oddGridFootBox_sound {D : Int} {a b e : IntCap.V} {A B E : Point R}
    (ha : Covers a (A.scalePow (D:R))) (hb : Covers b (B.scalePow (D:R))) (he : Covers e (E.scalePow (D:R))) :
    Covers (oddGridFootBox D a b e) ((diameterGridFoot A B E).scalePow ((D:R)*(D:R)*(D:R))) := by
  have cov := V.sub_sound (witnessGridScale1155_sound (D*D) (V.add_sound ha hb))
    (V.cmul_sound (gridBoxConj_sound (V.sub_sound ha hb)) (V.cmul_sound hb he))
  change Covers (oddGridFootBox D a b e) _ at cov
  have eq := scaledGridFoot_coord (D:R) A B E
  unfold turn at eq
  rw [Ring.intCast_mul,eq] at cov
  exact cov

theorem oddGridPowerBox_sound {D : Int} {a b e c d : IntCap.V} {A B E C F : Point R}
    (ha : Covers a (A.scalePow (D:R))) (hb : Covers b (B.scalePow (D:R))) (he : Covers e (E.scalePow (D:R)))
    (hc : Covers c (C.scalePow (D:R))) (hd : Covers d (F.scalePow (D:R))) (hcf : C≠F) :
    Contains (oddGridPowerBox D a b e c d)
      (((D:R)*(D:R)*(D:R))*((D:R)*(D:R)*(D:R))*
       (diameterCarrier C F hcf).power (diameterGridFoot A B E)) := by
  have h := I.sub_sound
    (V.normSq_sound (V.sub_sound (oddGridFootBox_sound ha hb he)
      (witnessGridScale1155_sound (D*D) (V.add_sound hc hd))))
    (V.normSq_sound (witnessGridScale1155_sound (D*D) (V.sub_sound hc hd)))
  change Contains (oddGridPowerBox D a b e c d) _ at h
  simp only [Ring.intCast_mul] at h
  have eq (s : R) (P Q X : Point R) :
      ((X.scalePow (s*s*s)).sub (((P.scalePow s).add (Q.scalePow s)).scalePow (s*s))).normSq -
      (((P.scalePow s).sub (Q.scalePow s)).scalePow (s*s)).normSq
      = (s*s*s)*(s*s*s)*((X.sub (P.add Q)).normSq-(P.sub Q).normSq) := by
    simp only [Point.scalePow,Point.add,Point.sub,Point.normSq]
    grind only
  rw [eq] at h
  exact h

theorem grid_scaled_sign_neg {D : Int} (dp : 0<D) {v : I} {f : R}
    (h : Contains v (((D:R)*(D:R)*(D:R))*((D:R)*(D:R)*(D:R))*f)) (hn : v.hi<0) : f<0 := by
  have t : 0<(D:R) := pos_intCast_of_pos D dp
  have tt := mul_pos (mul_pos t t) t
  have p := mul_pos tt tt
  have h₁ := h.2
  have h₂ : (v.hi:R)<0 := neg_intCast_of_neg _ hn
  by_cases ff : f<0
  · exact ff
  · have k := mul_nonneg (show 0≤((D:R)*(D:R)*(D:R))*((D:R)*(D:R)*(D:R)) by grind) (show 0≤f by grind)
    grind only

theorem grid_scaled_sign_pos {D : Int} (dp : 0<D) {v : I} {f : R}
    (h : Contains v (((D:R)*(D:R)*(D:R))*((D:R)*(D:R)*(D:R))*f)) (hp : 0<v.lo) : 0<f := by
  have t : 0<(D:R) := pos_intCast_of_pos D dp
  have tt := mul_pos (mul_pos t t) t
  have p := mul_pos tt tt
  have h₁ := h.1
  have h₂ : 0<(v.lo:R) := pos_intCast_of_pos _ hp
  by_cases ff : 0<f
  · exact ff
  · have k := mul_nonneg (show 0≤((D:R)*(D:R)*(D:R))*((D:R)*(D:R)*(D:R)) by grind) (show 0≤ -f by grind)
    grind only

#print axioms oddGridPowerBox_sound
#print axioms grid_scaled_sign_neg
#print axioms grid_scaled_sign_pos

theorem Polygon.grid_integer_row_excludes_boundary {n : Nat} (P : Polygon n)
    (D : Int) (dp : 0<D) (T : Fin n→IntCap.V)
    (covers : ∀ i,Covers (T i) ((P.vert i).scalePow (D:R)))
    (a b c d ga gb ge ha hb he : Fin n)
    (ab : a≠b) (cd : c≠d) (AB : P.chord a b ab≠P.chord c d cd)
    (gdef : (ga=a ∧ gb=b) ∨ (ga=b ∧ gb=a)) (gne : ge≠gb)
    (hdef : (ha=a ∧ hb=b) ∨ (ha=b ∧ hb=a)) (hne : he≠hb)
    (gcheck : (oddGridPowerBox D (T ga) (T gb) (T ge) (T c) (T d)).hi<0)
    (hcheck : 0<(oddGridPowerBox D (T ha) (T hb) (T he) (T c) (T d)).lo)
    (S : PlaneSet) (con : Connected S) (on : ∀ x,S x→(P.chord a b ab).has x)
    (reg : ∀ x,S x→regular P.carriers P.marks x)
    (p q : Point R) (pq : p≠q) (ap : (P.chord a b ab).has p) (bp : (P.chord c d cd).has p)
    (aq : (P.chord a b ab).has q) (bq : (P.chord c d cd).has q)
    (pc : BoxClosure S p) (qc : BoxClosure S q) : False := by
  have rev : P.chord a b ab=P.chord b a (Ne.symm ab) :=
    diameterCarrier_symm _ _ (fun h=>ab (P.vert_injective h))
  have G : (P.chord a b ab).has (P.gridFoot ga gb ge) ∧
      ¬regular P.carriers P.marks (P.gridFoot ga gb ge) := by
    rcases gdef with ⟨i,j⟩|⟨i,j⟩
    · rw [i,j]
      exact P.gridFoot_vertex a b ge ab (by rwa [j] at gne)
    · rw [i,j,rev]
      exact P.gridFoot_vertex b a ge (Ne.symm ab) (by rwa [j] at gne)
  have H : (P.chord a b ab).has (P.gridFoot ha hb he) ∧
      ¬regular P.carriers P.marks (P.gridFoot ha hb he) := by
    rcases hdef with ⟨i,j⟩|⟨i,j⟩
    · rw [i,j]
      exact P.gridFoot_vertex a b he ab (by rwa [j] at hne)
    · rw [i,j,rev]
      exact P.gridFoot_vertex b a he (Ne.symm ab) (by rwa [j] at hne)
  have jj : P.vert c≠P.vert d := fun h=>cd (P.vert_injective h)
  have gn : (P.chord c d cd).power (P.gridFoot ga gb ge)<0 :=
    grid_scaled_sign_neg dp (oddGridPowerBox_sound (covers _) (covers _) (covers _) (covers _) (covers _) jj) gcheck
  have hp : 0<(P.chord c d cd).power (P.gridFoot ha hb he) :=
    grid_scaled_sign_pos dp (oddGridPowerBox_sound (covers _) (covers _) (covers _) (covers _) (covers _) jj) hcheck
  exact no_regular_edge_crossing_both_with_grid_blockers _ _ _ _ AB _ con on reg _ _ _ _ pq
    ap bp aq bq pc qc G.1 H.1 G.2 H.2 gn hp

def oddGridDiscBox (a b c d : IntCap.V) : I :=
  let r := (a.sub b).normSq
  let s := (c.sub d).normSq
  let Δ := ((a.add b).sub (c.add d)).normSq
  ((⟨4,4⟩ : I).mul (r.mul s)).sub ((r.add s).sub Δ).sq

theorem oddGridDiscBox_sound {a b c d : IntCap.V} {A B C F : Point R}
    (ha : Covers a A) (hb : Covers b B) (hc : Covers c C) (hd : Covers d F) :
    Contains (oddGridDiscBox a b c d)
      (4*((A.sub B).normSq*(C.sub F).normSq)-
        (((A.sub B).normSq+(C.sub F).normSq-((A.add B).sub (C.add F)).normSq)*
         ((A.sub B).normSq+(C.sub F).normSq-((A.add B).sub (C.add F)).normSq))) := by
  have r := V.normSq_sound (V.sub_sound ha hb)
  have s := V.normSq_sound (V.sub_sound hc hd)
  have sep := V.normSq_sound (V.sub_sound (V.add_sound ha hb) (V.add_sound hc hd))
  have D := I.sub_sound (I.add_sound r s) sep
  have E : Contains (⟨4,4⟩ : I) (4:R) := by
    have h : ((4:Int):R)=4 := by
      change (((4:Nat):Int):R)=4
      rw [Ring.intCast_natCast]; rfl
    unfold Contains
    simp [h]
  exact I.sub_sound (I.mul_sound E (I.mul_sound r s)) (I.sq_sound D)

#print axioms Polygon.grid_integer_row_excludes_boundary
#print axioms oddGridDiscBox_sound
end A359AllOrder
