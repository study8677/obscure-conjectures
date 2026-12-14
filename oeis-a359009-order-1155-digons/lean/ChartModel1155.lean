import AllOrderDigonAffine
import N1155ChartSymmetry
import IncidenceAudit1155

namespace N1155
open A359AllOrder IntCap AwgnCompletion Lean.Grind A359Topology
local notation "R" => RatCompletion
local notation "Iso" => A359AllOrder.AffineHomeo
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

theorem faithful_of_primitive1155 (a : Point R) (u : a.normSq=1)
    (p : ∀ k,0<k→k<1155→a.cpow k≠Point.one) :
    Function.Injective (fun i : Fin 1155 => a.cpow i.val) := by
  have LT (i j : Nat) (h : i<j) (hj : j<1155) (eq : a.cpow i=a.cpow j) : False := by
    let d := j-i
    have z : i+d=j := by dsimp [d];omega
    have k : turn (a.cpow i) Point.one=turn (a.cpow i) (a.cpow d) := by
      rw [turn_one_right,←turn_pows,z,eq]
    have Q := turn_injective _ (cpow_unit a u i) k
    exact p d (by dsimp [d];omega) (by dsimp [d];omega) Q.symm
  intro i j h
  apply Fin.ext
  by_cases e : i.val=j.val
  · exact e
  · by_cases z : i.val<j.val
    · exact False.elim (LT i.val j.val z j.isLt h)
    · exact False.elim (LT j.val i.val (by omega) i.isLt h.symm)

noncomputable def labeledCarrier1155 (P : Polygon 1155) (i j : Nat) (h : IsLabel i j) : Carrier :=
  P.chord ⟨i,by have := h.1;have := h.2;omega⟩ ⟨j,h.2⟩
    (by intro e;have t := congrArg Fin.val e;change i=j at t;have := h.1;omega)

theorem labeledCarrier_mem1155 (P : Polygon 1155) (i j : Nat) (h : IsLabel i j) :
    labeledCarrier1155 P i j h∈P.carriers :=
  (P.carriers_iff _).mpr ⟨_,_,_,rfl⟩

theorem chord_symmetry_model1155 (P : Polygon 1155) (i j : Fin 1155) (h : i≠j) :
    P.chord j i (Ne.symm h)=P.chord i j h := by
  apply Carrier.ext_fields
  · change (P.vert j).add (P.vert i)=(P.vert i).add (P.vert j)
    apply point_ext_rc <;> simp only [Point.add] <;> grind only
  · change ((P.vert j).sub (P.vert i)).normSq=((P.vert i).sub (P.vert j)).normSq
    simp only [Point.normSq,Point.sub]
    grind only

theorem carrier_has_label1155 (P : Polygon 1155) (C : Carrier) (h : C∈P.carriers) :
    ∃ i j, ∃ h : IsLabel i j, C=labeledCarrier1155 P i j h := by
  obtain ⟨i,j,ne,rfl⟩ := (P.carriers_iff _).mp h
  have A : i.val≠j.val := fun e=>ne (Fin.ext e)
  by_cases e : i.val<j.val
  · exact ⟨_,_,⟨e,j.isLt⟩,rfl⟩
  · exact ⟨j.val,i.val,⟨by omega,i.isLt⟩,(chord_symmetry_model1155 P i j ne).symm⟩

theorem labelCarrier_chartPower_recovered1155 (P : Polygon 1155) (i j : Nat) (h : IsLabel i j) (z : Point R) :
    (labeledCarrier1155 P i j h).power (chartBack P.gen z)=chartPower P.gen i j z := rfl

theorem carrier_inj_power1155 (A B : Carrier) (h : A.power=B.power) : A=B := by
  have at0 := congrFun h (⟨0,0⟩ : Point R)
  have atX := congrFun h (⟨1,0⟩ : Point R)
  have atY := congrFun h (⟨0,1⟩ : Point R)
  simp only [Carrier.power,circlePower,Point.sub,Point.normSq] at at0 atX atY
  have x : A.center.x=B.center.x := by grind only
  have y : A.center.y=B.center.y := by grind only
  have r : A.rsq=B.rsq := by grind only
  exact Carrier.ext_fields (point_ext_rc _ _ x y) r

theorem labelCarrier_inj_chartPower1155 (P : Polygon 1155) (n : (frame P.gen).normSq≠0)
    {i j k l : Nat} (a : IsLabel i j) (b : IsLabel k l) (eq : chartPower P.gen i j=chartPower P.gen k l) :
    labeledCarrier1155 P i j a=labeledCarrier1155 P k l b := by
  apply carrier_inj_power1155
  funext z
  have E := congrFun eq (chart P.gen z)
  rw [←labelCarrier_chartPower_recovered1155 P i j a,←labelCarrier_chartPower_recovered1155 P k l b,back_chart P.gen z n] at E
  exact E

theorem chart_marks_recovered1155 (P : Polygon 1155) (z : Point R) :
    OnRegularVertex P.gen z ↔ chartBack P.gen z∈P.marks := by
  constructor
  · rintro ⟨i,hi,rflEq⟩
    exact List.mem_ofFn.mpr ⟨⟨i,hi⟩,rflEq.symm⟩
  · intro h
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp h
    exact ⟨i.val,i.isLt,eq.symm⟩

theorem chart_away_recovered1155 (P : Polygon 1155) (z : Point R) :
    GraphAway P.gen z ↔ away P.carriers (chartBack P.gen z) := by
  constructor
  · intro h g
    obtain ⟨c,cm,on⟩ := g
    obtain ⟨i,j,l,rfl⟩ := carrier_has_label1155 P c cm
    exact h i j l on
  · intro h i j l p
    exact h ⟨labeledCarrier1155 P i j l,labeledCarrier_mem1155 P i j l,p⟩

theorem chart_regular_recovered1155 (P : Polygon 1155) (n : (frame P.gen).normSq≠0) (z : Point R) :
    GraphRegular P.gen z ↔ regular P.carriers P.marks (chartBack P.gen z) := by
  constructor
  · rintro ⟨nm,i,j,l,on,U⟩
    refine ⟨fun h=>nm ((chart_marks_recovered1155 P z).mpr h),labeledCarrier1155 P i j l,
      labeledCarrier_mem1155 P i j l,on,?_⟩
    intro c cm cp
    obtain ⟨a,b,q,rfl⟩ := carrier_has_label1155 P c cm
    exact labelCarrier_inj_chartPower1155 P n q l (U a b q cp)
  · rintro ⟨nm,C,m,on,U⟩
    obtain ⟨i,j,l,rfl⟩ := carrier_has_label1155 P C m
    refine ⟨fun h=>nm ((chart_marks_recovered1155 P z).mp h),i,j,l,on,?_⟩
    intro a b q zeros
    have E := U (labeledCarrier1155 P a b q) (labeledCarrier_mem1155 P a b q) zeros
    funext t
    rw [←labelCarrier_chartPower_recovered1155 P a b q,←labelCarrier_chartPower_recovered1155 P i j l,E]

noncomputable def chartToPhysical1155 (a : Point R) (n : (frame a).normSq≠0) : Iso :=
  ⟨chartBack a,chart a,(fun p=>back_chart a p n),(fun p=>chart_back a p n),chart_seq_cont a,chart_seq a⟩

theorem chart_to_physical_sets1155 (P : Polygon 1155) (n : (frame P.gen).normSq≠0) :
    let T := chartToPhysical1155 P.gen n
    T.image (GraphAway P.gen)=away P.carriers ∧ T.image (GraphRegular P.gen)=regular P.carriers P.marks := by
  let T := chartToPhysical1155 P.gen n
  constructor <;> funext p <;> apply propext
  · change GraphAway P.gen (T.inv p) ↔ away P.carriers p
    have z := chart_away_recovered1155 P (T.inv p)
    change _ ↔ away P.carriers (T.to (T.inv p)) at z
    rwa [T.ti] at z
  · change GraphRegular P.gen (T.inv p) ↔ regular P.carriers P.marks p
    have z := chart_regular_recovered1155 P n (T.inv p)
    change _ ↔ regular P.carriers P.marks (T.to (T.inv p)) at z
    rwa [T.ti] at z

#print axioms chart_to_physical_sets1155
end N1155
