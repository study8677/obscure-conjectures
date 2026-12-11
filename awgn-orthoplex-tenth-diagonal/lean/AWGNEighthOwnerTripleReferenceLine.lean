import AWGNEighthMergedOneLine
import AWGNEighthPairTwoPolarCompactDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 2100000 in
theorem owner_three_reference_compact_line {n k : Nat}
    (U P : Nat→Fin (n+4)→R) (W Y : Nat→Fin n→Fin (n+4)→R)
    (W0 Y0 : Fin n→Fin (n+4)→R) (g : Nat→Fin n→R) (gL : Fin n→R)
    (a b : Nat→R) (K : R) (own : Fin n→Prop)
    (R3 : Nat→Fin 3→Fin (n+4)→R) (ref : Fin 3→Fin (n+4)→R)
    (wi : CoordinateIndependent W0) (ri : CoordinateIndependent ref)
    (rn : ∀ j i,dot (W0 i) (ref j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (a0 : ∀ t,0≤a t) (al : RealConverges a 0) (b0 : ∀ t,0≤b t)
    (own0 : ∀ t i,own i→dot (W t i) (P t)=0)
    (gp : ∀ t i,¬own i→0<g t i)
    (gl : ∀ i,¬own i→RealConverges (fun t=>g t i) (gL i))
    (bl : ∀ i,¬own i→RealConverges (fun t=>b t/g t i) 0)
    (YL : ∀ i,¬own i→∀ j,RealConverges (fun t=>g t i*Y t i j) (Y0 i j))
    (cap : ∀ t i,¬own i→dot (U t) (Y t i)≤K)
    (err : ∀ t i,¬own i→realAbs (dot (U t) (Y t i)-dot (P t) (Y t i))≤a t*(K-dot (U t) (Y t i)))
    (axis : ∀ t i,¬own i→realAbs (dot (W t i) (P t))≤b t*(K-dot (U t) (Y t i)))
    (rL : ∀ i j,RealConverges (fun t=>R3 t i j) (ref i j))
    (rz : ∀ t i,dot (R3 t i) (P t)=0)
    (F : Nat→Fin k→Fin (n+4)→R) (f : Fin k→Fin (n+4)→R)
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (f i j))
    (fn : ∀ i j,dot (W0 j) (f i)=0) (fr : ∀ i j,dot (ref j) (f i)=0)
    (fc : ∀ t i,dot (U t) (F t i)≤K)
    (fe : ∀ t i,realAbs (dot (U t) (F t i)-dot (P t) (F t i))≤a t*(K-dot (U t) (F t i))) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      TargetMacroLimitEdges k (fun t=>U (σ t)) (fun t=>F (σ t)) := by
  let X := fun t (_ : Fin 1)=>P t
  obtain ⟨σ,ss,omega0,v,box,wl,vl,mass,_,_⟩ := simultaneous_compact_mixed_scale X
  let w := fun t=>compactSiteWeight (X (σ t)) 0
  have wn t : 0≤w t := AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _)
  have Ls (x : Nat→R) (l : R) (h : RealConverges x l) := limit_along_strict_steps x l h σ ss
  have head := own_rows_compact_profile_normal (fun t=>U (σ t)) (fun t=>P (σ t))
    (fun t=>W (σ t)) (fun t=>Y (σ t)) (fun t=>g (σ t)) w
    (fun t=>a (σ t)) (fun t=>b (σ t)) K (omega0 0) (v 0) W0 Y0 gL own
    (wl 0) wn (Ls _ _ al) (fun t=>b0 (σ t)) (vl 0)
    (fun i j=>Ls _ _ (WL i j)) (fun t=>own0 (σ t)) (fun t=>gp (σ t))
    (fun i no=>Ls _ _ (gl i no)) (fun i no=>Ls _ _ (bl i no))
    (fun i no j=>Ls _ _ (YL i no j)) (fun t=>cap (σ t)) (fun t=>err (σ t)) (fun t=>axis (σ t))
  have vref i : dot (ref i) (v 0)=0 := by
    have H := limit_dot _ _ _ _ (fun j=>Ls _ _ (rL i j)) (vl 0)
    have Z : (fun t=>dot (R3 (σ t) i) (fun j=>w t*P (σ t) j))=(fun _=>0) := by
      funext t;rw [dot_scale_right_real,rz,AwgnFieldToolkit.mul_zero]
    rw [Z] at H
    exact limit_unique _ _ _ H (limit_const 0)
  let E : Fin (n+3)→Fin (n+4)→R := joinVectors W0 ref
  have Ei : CoordinateIndependent E := AwgnFieldProjection.independent_orthogonal_join W0 ref wi ri (fun i j=>rn j i)
  have NE x (nW : ∀ j,dot (W0 j) x=0) (nR : ∀ j,dot (ref j) x=0) i : dot (E i) x=0 := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [E,joinVectors,Fin.addCases_left] using nW i
    · simpa only [E,joinVectors,Fin.addCases_right] using nR i
  have EX i : RelativeScoreTail (fun t=>dot (U (σ t)) (F (σ t) i))
      (fun t=>dot (P (σ t)) (F (σ t) i)) K :=
    ⟨fun t=>fc (σ t) i,fun t=>a (σ t),fun _=>0,fun t=>a0 (σ t),fun _=>AwgnFieldToolkit.le_refl,
      Ls _ _ al,limit_const 0,fun t=>by rw [AwgnFieldToolkit.add_zero];exact fe (σ t) i⟩
  have fl i j := Ls _ _ (fL i j)
  refine ⟨σ,ss,?_⟩
  rcases merged_one_line_compact_selector E Ei (fun t=>U (σ t)) (fun t=>P (σ t))
    (fun t=>F (σ t)) (fun t=>F (σ t)) (omega0 0) w (v 0) f K
    (box 0).1 wn (wl 0) (vl 0) (mass 0) fl fl (NE _ head vref) (fun i=>NE _ (fn i) (fr i)) EX with ans|⟨Ed,Ct,Dp,Ne,sc,ls,sm⟩
  · exact ans
  · exact finite_selector_lift_target _ _ Ed Ct Dp Ne sc ls sm

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
