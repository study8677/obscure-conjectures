import AWGNOppositeBalance
import AWGNPlanarOppositeClassification
import AWGNPhysicalOppositeTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum coordinates dot_coordinates basisVec)

def oppositeHorizontal {m : Nat} (p q : R) (z : Fin (m+2)→R) : R :=
  p*normalTail z 0+q*normalTail z 1

def oppositePerpTail (p q : R) (i : Fin 2) : R :=
  oppositeCoeff (-q) p i

noncomputable def oppositeVertical {m : Nat} (p q : R) (z : Fin (m+2)→R) : R :=
  (p*normalTail z 1-q*normalTail z 0)/(p*p+q*q)

theorem opposite_tail_coordinate_identity {m : Nat} (p q : R) (D : 0<p*p+q*q)
    (z : Fin (m+2)→R) (h : oppositeHorizontal p q z=0) :
    normalTail z=fun j=>oppositeVertical p q z*oppositePerpTail p q j := by
  let a := oppositeVertical p q z
  have M : a*(p*p+q*q)=p*normalTail z 1-q*normalTail z 0 :=
    AwgnFieldToolkit.div_mul_cancel (by grind)
  change p*normalTail z 0+q*normalTail z 1=0 at h
  funext i
  have E : i=0 ∨ i=1 := by omega
  rcases E with E|E <;> subst i
  · change normalTail z 0=a*(-q)
    grind
  · change normalTail z 1=a*p
    grind

theorem opposite_normal_plane_identity {m : Nat} (V : Fin m→Fin (m+2)→R)
    (h : TrivialKernel (normalHead V)) (p q : R) (D : 0<p*p+q*q)
    (z : Fin (m+2)→R) (hn : ∀ i,dot (V i) z=0)
    (hx : oppositeHorizontal p q z=0) :
    z=(fun j=>oppositeVertical p q z*normalGraph V h (oppositePerpTail p q) j) := by
  let W := normalGraph V h (oppositePerpTail p q)
  let a := oppositeVertical p q z
  apply normal_graph_same_tail V h z (fun j=>a*W j) hn
  · intro i
    rw [dot_scale_right_real,normal_graph_orthogonal]
    grind
  · rw [opposite_tail_coordinate_identity p q D z hx]
    funext j
    change a*oppositePerpTail p q j=a*normalTail W j
    rw [normal_tail_graph]

theorem opposite_horizontal_of_coordinates {m k : Nat} (p q : R)
    (Y : Fin k→Fin (m+2)→R) (α : Fin k→R) :
    oppositeHorizontal p q (coordinates Y α)=finSum (fun i=>α i*oppositeHorizontal p q (Y i)) := by
  unfold oppositeHorizontal
  change p*finSum (fun i=>α i*normalTail (Y i) 0)+q*finSum (fun i=>α i*normalTail (Y i) 1)=_
  rw [←AwgnFieldProjection.finSum_scale,←AwgnFieldProjection.finSum_scale,←AwgnFieldProjection.finSum_add]
  congr
  funext i
  grind

theorem planar_opposite_finite_polar (a b r : PlanarAux.Point)
    (hop : PlanarAux.OppositePlanarRays a b)
    (ac : PlanarAux.score a r≤0) (bc : PlanarAux.score b r≤0) :
    PlanarAux.score a r=0 := by
  obtain ⟨p,q,hp,hq,hx,hy⟩ := hop
  have E : p*PlanarAux.score a r+q*PlanarAux.score b r=0 := by
    unfold PlanarAux.score
    have L := congrArg (fun u : R=>u*r.x) hx
    have M := congrArg (fun u : R=>u*r.y) hy
    grind
  have G := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt hq) (show 0≤ -PlanarAux.score b r by grind)
  by_cases H : PlanarAux.score a r=0
  · exact H
  · have F := AwgnFieldToolkit.mul_pos hp (show 0< -PlanarAux.score a r by grind)
    grind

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
