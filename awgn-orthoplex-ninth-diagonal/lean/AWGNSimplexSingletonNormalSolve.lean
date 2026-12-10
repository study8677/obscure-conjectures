import AWGNTriangleSingletonNormalSolve
import AWGNStableThreeReferenceBalance
import AWGNNormalPlaneGraph
import AWGNSimplexDensityRateRoom

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_pos le_of_lt mul_nonneg mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 2400000 in
/-- Two normalized triangle rays with independent limits, plus the
opposing singleton, suffice to cancel the entire moving normal part.
The raw triangle weights do not require any two inverse scales to be
comparable, and only the final mixture needs to be mass-normalized. -/
theorem simplex_singleton_normal_solve {n h : Nat}
    (W : Nat→Fin n→Fin (n+(h+1))→R) (head : ∀ t,TrivialKernel (normalHead (W t)))
    (A : Nat→Fin (h+1)→Fin (n+(h+1))→R) (B : Nat→Fin (n+(h+1))→R)
    (an : ∀ t i k,dot (A t i) (W t k)=0) (bn : ∀ t k,dot (B t) (W t k)=0)
    (α u : Nat→Fin (h+1)→R) (w z : Nat→R)
    (ap : ∀ t i,0<α t i) (_up : ∀ t i,0<u t i) (wp : ∀ t,0<w t) (zp : ∀ t,0<z t)
    (a : Fin h→Fin (h+1)→R) (b m : Fin (h+1)→R) (c : R)
    (al : ∀ i j,RealConverges (fun t=>u t i.succ*normalTail (A t i.succ) j) (a i j))
    (bl : ∀ j,RealConverges (fun t=>z t*normalTail (B t) j) (b j))
    (ml : ∀ j,RealConverges (fun t=>w t*normalTail (coordinates (A t) (α t)) j) (m j))
    (small : ∀ i,RealConverges (fun t=>u t i/(w t*α t i)) 0)
    (hi : CoordinateIndependent (Fin.cases b a)) (cp : 0<c) (opp : ∀ j,m j= -(c*b j)) :
    ∃ J : Nat, ∃ δ : Nat→Fin h→R, ∃ θ : Nat→Fin (h+1)→R, ∃ r : Nat→R,
      (∀ i,RealConverges (fun t=>δ t i) 0) ∧
      (∀ t,0<r t) ∧ RealConverges (fun t=>w (t+J)*r t/z (t+J)) c ∧
      (∀ t,θ t 0=α (t+J) 0) ∧
      (∀ t i,θ t i.succ=α (t+J) i.succ+δ t i*u (t+J) i.succ/w (t+J)) ∧
      (∀ t i,3*α (t+J) i/4≤θ t i ∧ θ t i≤5*α (t+J) i/4) ∧
      (∀ t j,coordinates (A (t+J)) (θ t) j+r t*B (t+J) j=0) := by
  let N : Nat→Fin (h+1)→Fin (h+1)→R := fun t=>Fin.cases
    (fun j=>z t*normalTail (B t) j) (fun i j=>u t i.succ*normalTail (A t i.succ) j)
  let v : Fin (h+1)→Fin (h+1)→R := Fin.cases b a
  let target := fun t j=> -(w t*normalTail (coordinates (A t) (α t)) j)
  let tc : Fin (h+1)→R := Fin.cases c (fun _ : Fin h=>0)
  have nL i j : RealConverges (fun t=>N t i j) (v i j) := Fin.cases (bl j) (fun i=>al i j) i
  have rep : coordinates v tc=(fun j=> -(m j)) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ]
    simp only [tc,v,Fin.cases_zero,Fin.cases_succ,AwgnFieldToolkit.zero_mul,
      AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero,opp]
    grind only
  obtain ⟨I,e,el,exactFit⟩ := moving_square_basis_exact_tail N v target _ tc hi nL
    (fun j=>limit_neg _ _ (ml j)) rep
  obtain ⟨J,bpos⟩ := limit_strict_positive_eventually (el 0) cp
  have close (i : Fin h) : ∃ J,∀ t,J≤t→
      -(1/4:R)≤e t i.succ*(u (t+I) i.succ/(w (t+I)*α (t+I) i.succ)) ∧
      e t i.succ*(u (t+I) i.succ/(w (t+I)*α (t+I) i.succ))≤1/4 := by
    have F := limit_mul _ _ _ _ (el i.succ) (convergence_after_common_tail _ _ (small i.succ) I)
    change RealConverges _ ((0:R)*0) at F
    rw [AwgnFieldToolkit.zero_mul] at F
    obtain ⟨Q,HQ⟩ := F (1/4) (by grind only)
    exact ⟨Q,fun t h=>by have H:=HQ t h;grind only⟩
  obtain ⟨K,close⟩ := general_finite_common_tail _ close
  let tail := fun t=>t+(J+K)
  let T := (J+K)+I
  let δ := fun t (i : Fin h)=>e (tail t) i.succ
  let d := fun t (i : Fin h)=>δ t i*u (t+T) i.succ/w (t+T)
  let θ : Nat→Fin (h+1)→R := fun t=>Fin.cases (α (t+T) 0) (fun i=>α (t+T) i.succ+d t i)
  let r := fun t=>e (tail t) 0*z (t+T)/w (t+T)
  have eq t : tail t+I=t+T := by unfold tail T;omega
  have eP t : 0<e (tail t) 0 := bpos _ (by unfold tail;omega)
  have rp t : 0<r t :=
    (dual_positive_quantities_nonzero _ _ (mul_pos (eP t) (zp (t+T))) (wp (t+T))).2.2.2
  refine ⟨T,δ,θ,r,fun i=>convergence_after_common_tail _ _ (el i.succ) (J+K),rp,?_,
    fun _=>rfl,fun _ _=>rfl,?_,?_⟩
  · have L : RealConverges (fun t=>e (tail t) 0) c := convergence_after_common_tail _ _ (el 0) (J+K)
    have A : (fun t=>w (t+T)*r t/z (t+T))=(fun t=>e (tail t) 0) := by
      funext t
      have ew := div_mul_cancel (a:=e (tail t) 0*z (t+T)) (show w (t+T)≠0 by have P:=wp (t+T);grind only)
      have z0 := div_mul_cancel (a:=1) (show z (t+T)≠0 by have P:=zp (t+T);grind only)
      dsimp [r]
      grind only
    rwa [A]
  · intro t i
    refine Fin.cases ?_ (fun j=>?_) i
    · change 3*α (t+T) 0/4≤α (t+T) 0 ∧ α (t+T) 0≤5*α (t+T) 0/4
      have P := ap (t+T) 0
      grind only
    · let k := e (tail t) j.succ*(u (t+T) j.succ/(w (t+T)*α (t+T) j.succ))
      have C := close (tail t) (by unfold tail;omega) j
      rw [eq] at C
      have A := ap (t+T) j.succ
      have J := mul_le_mul_of_nonneg_right C.1 (le_of_lt A)
      have K := mul_le_mul_of_nonneg_right C.2 (le_of_lt A)
      have E : k*α (t+T) j.succ=d t j := by
        have W := wp (t+T)
        have P := (dual_positive_quantities_nonzero _ _ W A).2.2.1
        have F := div_mul_cancel (a:=u (t+T) j.succ) P
        have D := div_mul_cancel (a:=δ t j*u (t+T) j.succ) (show w (t+T)≠0 by grind only)
        have inv := div_mul_cancel (a:=1) (show w (t+T)≠0 by grind only)
        have M : (k*α (t+T) j.succ)*w (t+T)=d t j*w (t+T) := by dsimp [k,d,δ];grind only
        have U := congrArg (fun x:R=>x*(1/w (t+T))) M
        grind only
      change 3*α (t+T) j.succ/4≤α (t+T) j.succ+d t j ∧ α (t+T) j.succ+d t j≤5*α (t+T) j.succ/4
      change -(1/4:R)*α (t+T) j.succ≤k*α (t+T) j.succ at J
      change k*α (t+T) j.succ≤(1/4:R)*α (t+T) j.succ at K
      rw [E] at J K
      grind only
  · intro t j
    let X := fun l=>coordinates (A (t+T)) (θ t) l+r t*B (t+T) l
    have Z : X=(fun _=>0) := by
      apply normal_graph_same_tail (W (t+T)) (head (t+T))
      · intro k
        unfold X
        rw [dot_comm (W (t+T) k),dot_add_left_real,dot_scale_left_real,
          dot_comm (coordinates (A (t+T)) (θ t)),dot_coordinates,bn]
        simp only [dot_comm (W (t+T) k),an,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
      · intro k
        rw [AwgnFieldProjection.dot_zero_right]
      · funext l
        have H := congrFun (exactFit (tail t)) l
        unfold coordinates at H
        rw [AwgnFieldProjection.finSum_succ] at H
        change e (tail t) 0*(z (tail t+I)*B (tail t+I) (Fin.natAdd n l))+
          finSum (fun i : Fin h=>δ t i*(u (tail t+I) i.succ*A (tail t+I) i.succ (Fin.natAdd n l)))=
          -(w (tail t+I)*coordinates (A (tail t+I)) (α (tail t+I)) (Fin.natAdd n l)) at H
        rw [eq] at H
        have ww : w (t+T)≠0 := by have J:=wp (t+T);grind only
        have rEq := div_mul_cancel (a:=e (tail t) 0*z (t+T)) ww
        have D i := div_mul_cancel (a:=δ t i*u (t+T) i.succ) ww
        have J := div_mul_cancel (a:=1) ww
        let q := Fin.natAdd n l
        have C :
            coordinates (A (t+T)) (θ t) q =
              coordinates (A (t+T)) (α (t+T)) q+
                finSum (fun i : Fin h=>d t i*A (t+T) i.succ q) := by
          unfold coordinates
          rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ]
          change α (t+T) 0*A (t+T) 0 q+
            finSum (fun i : Fin h=>(α (t+T) i.succ+d t i)*A (t+T) i.succ q)=_
          have E : (fun i : Fin h=>(α (t+T) i.succ+d t i)*A (t+T) i.succ q)=
              (fun i=>α (t+T) i.succ*A (t+T) i.succ q+d t i*A (t+T) i.succ q) := by
            funext i
            grind only
          rw [E,AwgnFieldProjection.finSum_add]
          grind only
        have F :
            w (t+T)*finSum (fun i : Fin h=>d t i*A (t+T) i.succ q)=
              finSum (fun i : Fin h=>δ t i*(u (t+T) i.succ*A (t+T) i.succ q)) := by
          rw [←AwgnFieldProjection.finSum_scale]
          congr 1
          funext i
          have H := D i
          change d t i*w (t+T)=_ at H
          grind only
        change X q=0
        unfold X
        rw [C]
        have W : w (t+T)*(coordinates (A (t+T)) (α (t+T)) q+
          finSum (fun i : Fin h=>d t i*A (t+T) i.succ q)+r t*B (t+T) q)=0 := by
          change _+finSum (fun i : Fin h=>δ t i*(u (t+T) i.succ*A (t+T) i.succ q))=_ at H
          grind only
        have P := congrArg (fun a:R=>(1/w (t+T))*a) W
        grind only
    exact congrFun Z j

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
