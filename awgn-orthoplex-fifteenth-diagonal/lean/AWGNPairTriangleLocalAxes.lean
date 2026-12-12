import AWGNPairTriangleTwoRegularLabels
import AWGNTenthTwoPairsThreeRegularFullSupport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)

abbrev pairTriangleBlockRank : Fin 2→Nat := Fin.cases 1 (fun _=>2)

theorem pair_triangle_width_rank (i : Fin 2) : pairTriangleBlockRank i+1=pairTriangleArity i :=
  Fin.cases (motive:=fun i=>pairTriangleBlockRank i+1=pairTriangleArity i) rfl (fun _=>rfl) i

def pairTriangleLocalTail (i : Fin 2) (j : Fin (pairTriangleBlockRank i)) : Fin (pairTriangleArity i) :=
  Fin.cast (pair_triangle_width_rank i) j.succ

theorem PairTriangleTwoRegularLabels.local_tail_independent {m d : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    (L : PairTriangleTwoRegularLabels base ω v) (r : Fin 2) :
    CoordinateIndependent (fun j=>v (L.A r (pairTriangleLocalTail r j))) := by
  let G := fun i : Fin 3=>v (L.A (pairTriangleTail i).1 (pairTriangleTail i).2)
  revert r
  apply Fin.cases (motive:=fun r=>CoordinateIndependent (fun j=>v (L.A r (pairTriangleLocalTail r j))))
  · have H := independent_injective_owner_subframe G L.ei (fun _ : Fin 1=>(0:Fin 3))
      (fun _ _ _=>Subsingleton.elim _ _)
    have eq : (fun _ : Fin 1=>G 0)=(fun j=>v (L.A 0 (pairTriangleLocalTail 0 j))) := by
      funext j
      obtain rfl : j=0 := Subsingleton.elim _ _
      rfl
    rwa [eq] at H
  · intro j
    obtain rfl : j=0 := Subsingleton.elim _ _
    have H := independent_injective_owner_subframe G L.ei (fun i : Fin 2=>i.succ)
      (fun _ _ h=>Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    exact H

theorem PairTriangleTwoRegularLabels.tails_orthogonal_implies_own_orthogonal {m d : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    (L : PairTriangleTwoRegularLabels base ω v) (r : Fin 2) (x : Fin d→R)
    (xt : ∀ i,dot (v (L.A r (pairTriangleLocalTail r i))) x=0) :
    ∀ i,dot (v (L.A r i)) x=0 := by
  let cast := Fin.cast (pair_triangle_width_rank r)
  have sum := congrArg (dot x) (L.lz r)
  rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_zero_right] at sum
  let S := fun i=>L.l r i*dot x (v (L.A r i))
  have H : finSum S=0 := sum
  have eq : finSum (fun i=>S (cast i))=0 := (cast_fin_sum (pair_triangle_width_rank r) S).trans H
  rw [AwgnFieldProjection.finSum_succ] at eq
  have tail : (fun i : Fin (pairTriangleBlockRank r)=>S (cast i.succ))=(fun _=>0) := by
    funext i
    change L.l r (cast i.succ)*dot x (v (L.A r (cast i.succ)))=0
    rw [dot_comm,show cast i.succ=pairTriangleLocalTail r i from rfl,xt,AwgnFieldToolkit.mul_zero]
  rw [tail,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at eq
  have zer : dot (v (L.A r (cast 0))) x=0 := by
    have p := L.lp r (cast 0)
    change L.l r (cast 0)*dot x (v (L.A r (cast 0)))=0 at eq
    have h := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show L.l r (cast 0)≠0 by grind only)
    have e := congrArg (fun u:R=>u*(1/L.l r (cast 0))) eq
    rw [dot_comm]
    grind only
  intro j
  let k := Fin.cast (pair_triangle_width_rank r).symm j
  have E : cast k=j := Fin.ext rfl
  rw [←E]
  exact Fin.cases (motive:=fun k=>dot (v (L.A r (cast k))) x=0) zer xt k

set_option maxHeartbeats 3800000 in
theorem three_axes_two_guards_full_span {n : Nat}
    (W : Fin n→Fin (n+5)→R) (V : Fin 3→Fin (n+5)→R)
    (D : Fin 2→Fin (n+5)→R) (WI : CoordinateIndependent W)
    (VI : CoordinateIndependent V) (DI : CoordinateIndependent D)
    (wv : ∀ i j,dot (W i) (V j)=0) (wd : ∀ i j,dot (W i) (D j)=0)
    (vd : ∀ i j,dot (V i) (D j)=0) (x : Fin (n+5)→R)
    (xw : ∀ i,dot (W i) x=0) (xv : ∀ i,dot (V i) x=0) (xd : ∀ i,dot (D i) x=0) :
    x=(fun _=>0) := by
  let H := joinVectors W V
  let G := joinVectors H D
  have HI : CoordinateIndependent H := AwgnFieldProjection.independent_orthogonal_join W V WI VI wv
  have hd i j : dot (H i) (D j)=0 := Fin.addCases (motive:=fun i=>dot (H i) (D j)=0)
    (fun i=>by simpa only [H,joinVectors,Fin.addCases_left] using wd i j)
    (fun i=>by simpa only [H,joinVectors,Fin.addCases_right] using vd i j) i
  have GI : CoordinateIndependent G := AwgnFieldProjection.independent_orthogonal_join H D HI DI hd
  have hx i : dot (H i) x=0 := Fin.addCases (motive:=fun i=>dot (H i) x=0)
    (fun i=>by simpa only [H,joinVectors,Fin.addCases_left] using xw i)
    (fun i=>by simpa only [H,joinVectors,Fin.addCases_right] using xv i) i
  have gx (i : Fin (n+5)) : dot x (G i)=0 := by
    rw [dot_comm]
    exact Fin.addCases (motive:=fun i=>dot (G i) x=0)
      (fun i=>by simpa only [G,joinVectors,Fin.addCases_left] using hx i)
      (fun i=>by simpa only [G,joinVectors,Fin.addCases_right] using xd i) i
  obtain ⟨c,hc⟩ := AwgnFieldProjection.basis_spans G GI x
  have Z := congrArg (dot x) hc
  rw [AwgnFieldProjection.dot_coordinates] at Z
  have zz : (fun i=>c i*dot x (G i))=(fun _=>0) := by funext i;rw [gx,AwgnFieldToolkit.mul_zero]
  rw [zz,AwgnFieldProjection.finSum_zero] at Z
  exact funext (AwgnFieldProjection.dot_self_eq_zero x Z.symm)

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
