import AWGNTenthWeightedFourPairsSingletonSixResidual
import AWGNTwelfthFirstMixedGuardFamilyPacket
import AWGNTwelfthCompactPlaneWithGuardRoutes
import AWGNTargetDotEdgesInjectiveLift
import AWGNThreeGroupSubtargetWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def FirstMixedGuardFamilyPacket.remainingGuardCircuit {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : LowOneGuardInitialActivationSixResidual B i j d P y} {I : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacket H I) (e : Fin B.b) : Prop :=
    let ρ := fun t=>H.stage.σ (R0.σ t)
    let C := fun u=>B.A (I u)
    let pc := fun u=>(P.cov (I u)).pk
    let UA := fun t=>coordinates (fun u=>Z (ρ t) (B.activatesOneSites i d u)) (H.stage.θ (R0.σ t))
    let UB := fun t u=>coordinates (fun a=>Z (ρ t) (C u a)) ((pc u).α (ρ t))
    let Raw : Nat→Fin ((2+f)+1)→Fin (n+6)→R := fun t=>Fin.cases (UA t) (Fin.addCases (UB t) (fun u=>Z (ρ t) (B.F u)))
    let xP := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (R0.head.p u)) (R0.head.hp t) (UA t)
    let RP := fun t k=>orthogonalResidual (fun a=>P.W (ρ t) ((pc k).p a)) ((pc k).h (ρ t)) (UB t k)
    let Proj : Nat→Fin ((2+f)+1)→Fin (n+6)→R := fun t=>Fin.cases (xP t) (Fin.addCases (RP t) (fun u=>Z (ρ t) (B.F u)))
    let g : Fin ((2+f)+1)→R := Fin.cases R0.Ω (Fin.addCases (fun u=>(pc u).weight) (fun _ : Fin f=>1))
    let V : Fin ((2+f)+1)→Fin (n+6)→R := Fin.cases R0.x (Fin.addCases (fun u=>(pc u).val) y)
    ((∀ a b,a≠b→RelativeScoreTail (fun t=>dot (Raw t a) (Raw t b)) (fun t=>dot (Proj t a) (Proj t b)) K) ∧
      ∃ z b : Nat,z+b=(2+f)+1 ∧
        ∃ J : Fin z→Fin ((2+f)+1),∃ L : Fin b→Fin ((2+f)+1),
          Function.Injective J ∧ Function.Injective L ∧ (∀ a,g (J a)=0) ∧ (∀ a,0<g (L a)) ∧
          (∀ a,(∃ j,J j=a) ∨ (∃ j,L j=a)) ∧
          let U : Fin (z+1)→Fin (n+6)→R := Fin.cases (v (B.D e)) (fun j=>V (J j))
          ∃ (a : Nat) (S : Fin (a+1)→Fin (z+1)) (c : Fin (a+1)→R),
            Function.Injective S ∧ (∀ i,0<c i) ∧ coordinates (fun i=>U (S i)) c=(fun _=>0) ∧
            (∀ j,CoordinateIndependent (fun i=>U (S (omitFamilyIndex j i)))) ∧
            (∀ j i,dot (U (S i)) (V (L j))=0) ∧
            (∀ l, (∀ j,S j≠l)→∀ j,dot (U (S j)) (U l)=0) ∧
            (a=1 ∨ (a=2 ∧ (∃ i,S i=0) ∧ (∀ j,V (L j)=(fun _=>0)) ∧ ∀ l,∃ j,S j=l)))

set_option maxHeartbeats 27000000 in
theorem FirstMixedGuardFamilyPacket.remaining_guard_plane_routes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : LowOneGuardInitialActivationSixResidual B i j d P y} {I : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacket H I) (ii : Function.Injective I)
    (ni : ∀ k,I k≠i)
    (rank : B.k i+(B.k (I 0)+B.k (I 1))=3)
    (e : Fin B.b) (ed : e≠d) (de : dot (v (B.D d)) (v (B.D e))=0)
    (dp : 0<dot (v (B.D e)) (v (B.D e)))
    (guardOr : ∀ u,dot (v (B.D d)) (P.cov (I u)).pk.val=0)
    (guardY : ∀ u,dot (v (B.D d)) (y u)=0)
    (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a)) :
    let ρ := fun t=>H.stage.σ (R0.σ t)
    let C := fun u=>B.A (I u)
    let pc := fun u=>(P.cov (I u)).pk
    let UA := fun t=>coordinates (fun u=>Z (ρ t) (B.activatesOneSites i d u)) (H.stage.θ (R0.σ t))
    let UB := fun t u=>coordinates (fun a=>Z (ρ t) (C u a)) ((pc u).α (ρ t))
    let _Raw : Nat→Fin ((2+f)+1)→Fin (n+6)→R := fun t=>Fin.cases (UA t) (Fin.addCases (UB t) (fun u=>Z (ρ t) (B.F u)))
    let xP := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (R0.head.p u)) (R0.head.hp t) (UA t)
    let RP := fun t k=>orthogonalResidual (fun a=>P.W (ρ t) ((pc k).p a)) ((pc k).h (ρ t)) (UB t k)
    let _Proj : Nat→Fin ((2+f)+1)→Fin (n+6)→R := fun t=>Fin.cases (xP t) (Fin.addCases (RP t) (fun u=>Z (ρ t) (B.F u)))
    let _g : Fin ((2+f)+1)→R := Fin.cases R0.Ω (Fin.addCases (fun u=>(pc u).weight) (fun _ : Fin f=>1))
    let _V : Fin ((2+f)+1)→Fin (n+6)→R := Fin.cases R0.x (Fin.addCases (fun u=>(pc u).val) y)
    Nonempty (ThreeGroupSubtargetWitness (fun D=>D∈base) Z B.F) ∨
    R0.remainingGuardCircuit e := by
  intro ρ C pc UA UB Raw xP RP Proj g V
  classical
  let good := fun D=>D∈base
  let A := B.activatesOneSites i d
  let E := B.activatesOneProbes i d
  have rs : StrictSteps ρ := strict_steps_compose_sequences H.stage.σ R0.σ H.stage.ss R0.ss
  let Lρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  let D0 := fun a : Fin (B.k (I 0))=>v (C 0 a.succ)
  let D1 := fun a : Fin (B.k (I 1))=>v (C 1 a.succ)
  let D := joinVectors D0 D1
  have ne01 : I 0≠I 1 := fun e=>(by decide : (0:Fin 2)≠1) (ii e)
  have di : CoordinateIndependent D := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent (I 0)) (B.tail_independent (I 1)) (fun a b=>B.ao _ _ ne01 a.succ b.succ)
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  let gg := fun u=>simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k (I u))=>⟨I u,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tz u a b : dot (P.W0 u) (v (C a b))=0 := geom.2.1 _ (B.am (I a) b) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am (I a) b)) u
  have EM u (a : Fin 2) (b : Fin (B.k (I a))) : dot (E u) (v (C a b.succ))=0 :=
    Fin.addCases (motive:=fun u=>dot (E u) (v (C a b.succ))=0)
      (fun u=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ao i (I a) (Ne.symm (ni a)) u.succ b.succ)
      (fun _=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right,dot_comm] using B.ed (I a) b.succ d) u
  let ED := joinVectors E D
  have EDi : CoordinateIndependent ED := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd di
    (fun u b=>Fin.addCases (motive:=fun b=>dot (E u) (D b)=0)
      (fun b=>by simpa only [D,joinVectors,Fin.addCases_left,D0] using EM u 0 b)
      (fun b=>by simpa only [D,joinVectors,Fin.addCases_right,D1] using EM u 1 b) b)
  let size : (B.k i+1)+(B.k (I 0)+B.k (I 1))=4 := by omega
  let E5 := fun a : Fin 4=>ED (Fin.cast size.symm a)
  have Ei5 : CoordinateIndependent E5 := independent_rows_cast size.symm _ EDi
  have orth a z (eZ : ∀ k,dot (E k) z=0) (bZ : ∀ (k : Fin 2) (l : Fin (B.k (I k))),dot (v (C k l.succ)) z=0) : dot (ED a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (ED a) z=0)
      (fun a=>by simpa only [ED,joinVectors,Fin.addCases_left] using eZ a)
      (fun a=>by
        simpa only [ED,joinVectors,Fin.addCases_right] using (Fin.addCases (motive:=fun a=>dot (D a) z=0)
          (fun a=>by simpa only [D,joinVectors,Fin.addCases_left,D0] using bZ 0 a)
          (fun a=>by simpa only [D,joinVectors,Fin.addCases_right,D1] using bZ 1 a) a)) a
  have e5w a b : dot (P.W0 a) (E5 b)=0 := by
    rw [dot_comm]
    apply orth _ _ (fun k=>(dot_comm _ _).trans (H.pW a k))
    exact fun k l=>(dot_comm _ _).trans (tz a k l.succ)
  have vw a b : dot (P.W0 b) (V a)=0 := Fin.cases (motive:=fun a=>dot (P.W0 b) (V a)=0) (R0.xW b)
    (fun a=>Fin.addCases (motive:=fun a=>dot (P.W0 b) (V a.succ)=0)
      (fun a=>by simpa only [V,Fin.cases_succ,Fin.addCases_left] using (pc a).Wval b)
      (fun a=>by simpa only [V,Fin.cases_succ,Fin.addCases_right] using geom.2.2 _ (B.fm a) _ (yl a) b) a) a
  let gi := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k i)=>⟨i,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have ep a k : dot (E a) (pc k).val=0 := Fin.addCases (motive:=fun a=>dot (E a) (pc k).val=0)
    (fun a=>by simpa only [pc,E,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using gi.2.1 a (Fin.castAdd f (I k)))
    (fun _=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using guardOr k) a
  have ey a k : dot (E a) (y k)=0 := Fin.addCases (motive:=fun a=>dot (E a) (y k)=0)
    (fun a=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right,Fin.addCases_left] using gi.2.1 a (Fin.natAdd B.q k))
    (fun _=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using guardY k) a
  have ve a b : dot (E5 b) (V a)=0 := Fin.cases (motive:=fun a=>dot (E5 b) (V a)=0)
    (orth _ _ R0.xE (fun k l=>R0.xB k l.succ))
    (fun a=>Fin.addCases (motive:=fun a=>dot (E5 b) (V a.succ)=0)
      (fun a=>by
        simp only [V,Fin.cases_succ,Fin.addCases_left]
        exact orth _ _ (fun k=>ep k a)
          (fun k l=>by simpa only [C,pc,Fin.addCases_left] using (gg k).2.1 l (Fin.castAdd f (I a))))
      (fun a=>by
        simp only [V,Fin.cases_succ,Fin.addCases_right]
        exact orth _ _ (fun k=>ey k a)
          (fun k l=>by simpa only [C,Fin.addCases_right] using (gg k).2.1 l (Fin.natAdd B.q a))) a) a
  let ar : Fin 3→Nat := Fin.cases ((B.k i+1)+1) (fun u=>B.k (I u)+1)
  let AA : (u : Fin 3)→Fin (ar u)→CentroidBlock m :=
    Fin.cases (motive:=fun u=>Fin (ar u)→CentroidBlock m) A C
  let lam : Nat→(u : Fin 3)→Fin (ar u)→R := fun t=>
    Fin.cases (motive:=fun u=>Fin (ar u)→R) (H.stage.θ (R0.σ t)) (fun u=>(pc u).α (ρ t))
  let prep : ∀ u,PreparedBlockCrossBudget (fun t=>P.W (ρ t)) (fun t=>Z (ρ t)) P.o good (fun t=>s (ρ t)) K P.S
    (AA u) (fun t=>lam t u) := Fin.cases (motive:=fun u=>PreparedBlockCrossBudget _ _ P.o good _ K P.S (AA u) (fun t=>lam t u))
      R0.head (fun u=>((pc u).rebase ρ rs).asPrepared (fun t=>sp (ρ t)))
  have aa u : ∀ a,good (AA u a) := Fin.cases (motive:=fun u=>∀ a,good (AA u a)) H.mem (fun u=>B.am (I u)) u
  have ca u a b : C u a≠A b := by
    refine Fin.addCases (motive:=fun b=>C u a≠A b) ?_ ?_ b
    · intro k;simpa only [A,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using B.dis (I u) i (ni u) a k
    · intro k;simpa only [A,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d (I u) a)
  have dd u v (ne : u≠v) : ∀ a b,AA u a≠AA v b := by
    revert ne
    refine Fin.cases (motive:=fun u=>u≠v→∀ a b,AA u a≠AA v b) ?_ ?_ u
    · exact Fin.cases (motive:=fun v=>0≠v→∀ a b,AA 0 a≠AA v b)
        (fun h=>(h rfl).elim) (fun v _ a b=>Ne.symm (ca v b a)) v
    · intro u
      exact Fin.cases (motive:=fun v=>u.succ≠v→∀ a b,AA u.succ a≠AA v b)
        (fun _=>ca u) (fun v n=>B.dis _ _ (fun e=>n (congrArg Fin.succ (ii e)))) v
  have af u v : ∀ a,B.F u≠AA v a := Fin.cases (motive:=fun v=>∀ a,B.F u≠AA v a)
    (H.fdis u) (fun v=>B.fa u (I v)) v
  have lp t u : ∀ a,0≤lam t u a := Fin.cases (motive:=fun u=>∀ a,0≤lam t u a)
    (fun a=>le_of_lt (H.stage.tp (R0.σ t) a)) (fun u a=>le_of_lt ((pc u).ap (ρ t) a)) u
  have lm t u : finSum (lam t u)=1 := Fin.cases (motive:=fun u=>finSum (lam t u)=1)
    (H.stage.tm (R0.σ t)) (fun u=>(pc u).am (ρ t)) u
  have pre := prepared_block_family_relative_scores ar (fun t=>P.W (ρ t)) (fun t=>Z (ρ t)) P.o good
    (fun t=>s (ρ t)) K P.S (fun t=>sp (ρ t)) AA aa dd lam lp lm prep B.F B.fm af
    (fun t u v ne=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (B.fm u) (B.fm v) (fun e=>ne (B.fi e)))
  have eqn : ((2+f)+1)=(3+f) := by omega
  let X : Nat→Fin (3+f)→Fin (n+6)→R := fun t=>Fin.addCases
    (fun u=>coordinates (fun a=>Z (ρ t) (AA u a)) (lam t u)) (fun u=>Z (ρ t) (B.F u))
  let Q : Nat→Fin (3+f)→Fin (n+6)→R := fun t=>Fin.addCases
    (fun u=>orthogonalResidual (fun a=>P.W (ρ t) ((prep u).p a)) ((prep u).hp t)
      (coordinates (fun a=>Z (ρ t) (AA u a)) (lam t u))) (fun u=>Z (ρ t) (B.F u))
  have xe t : Raw t=(fun u=>X t (Fin.cast eqn u)) := by
    have H : (fun u=>coordinates (fun a=>Z (ρ t) (AA u a)) (lam t u))=Fin.cases (UA t) (UB t) := by
      funext u
      exact Fin.cases (motive:=fun u=>coordinates (fun a=>Z (ρ t) (AA u a)) (lam t u)=Fin.cases (UA t) (UB t) u)
        rfl (fun _=>rfl) u
    funext u
    simpa only [X,H,Raw] using (first_group_then_tail (UA t) (UB t) (fun u=>Z (ρ t) (B.F u)) eqn u).symm
  have pe t : Proj t=(fun u=>Q t (Fin.cast eqn u)) := by
    have H : (fun u=>orthogonalResidual (fun a=>P.W (ρ t) ((prep u).p a)) ((prep u).hp t)
        (coordinates (fun a=>Z (ρ t) (AA u a)) (lam t u)))=Fin.cases (xP t) (RP t) := by
      funext u
      exact Fin.cases (motive:=fun u=>orthogonalResidual (fun a=>P.W (ρ t) ((prep u).p a)) ((prep u).hp t)
        (coordinates (fun a=>Z (ρ t) (AA u a)) (lam t u))=Fin.cases (xP t) (RP t) u) rfl (fun _=>rfl) u
    funext u
    simpa only [Q,H,Proj] using (first_group_then_tail (xP t) (RP t) (fun u=>Z (ρ t) (B.F u)) eqn u).symm
  have rel u v (ne : u≠v) : RelativeScoreTail (fun t=>dot (Raw t u) (Raw t v)) (fun t=>dot (Proj t u) (Proj t v)) K := by
    simpa only [xe,pe,X,Q] using pre (Fin.cast eqn u) (Fin.cast eqn v)
      (fun e=>ne (Fin.ext (congrArg (fun u : Fin (3+f)=>u.val) e)))
  let wt : Nat→Fin ((2+f)+1)→R := fun t u=>Fin.cases (compactSiteWeight (fun _ : Fin 1=>xP t) 0)
    (Fin.addCases (fun v=>compactSiteWeight (fun _ : Fin 1=>RP t v) 0) (fun _ : Fin f=>(1:R))) u
  have Ω0 : 0≤R0.Ω := limit_preserves_le _ _ _ _ (limit_const 0) R0.wL
    ⟨0,fun t _=>le_of_lt (compact_weight_positive _ _)⟩
  have wp t u : 0<wt t u := Fin.cases (motive:=fun u=>0<wt t u) (compact_weight_positive _ _)
    (fun u=>Fin.addCases (motive:=fun u=>0<wt t u.succ)
      (fun u=>by simpa only [wt,Fin.cases_succ,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>RP t u) 0)
      (fun u=>by simp only [wt,Fin.cases_succ,Fin.addCases_right];grind only) u) u
  have gp u : 0≤g u := Fin.cases (motive:=fun u=>0≤g u) Ω0
    (fun u=>Fin.addCases (motive:=fun u=>0≤g u.succ)
      (fun u=>by simpa only [g,Fin.cases_succ,Fin.addCases_left] using (pc u).weight0)
      (fun u=>by simp only [g,Fin.cases_succ,Fin.addCases_right];grind only) u) u
  have nz u : g u=0→∃ a,V u a≠0 := Fin.cases (motive:=fun u=>g u=0→∃ a,V u a≠0)
    (fun z=>by
      apply Classical.byContradiction
      intro h
      have E : R0.x=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>h ⟨a,e⟩))
      have M := R0.mass
      change R0.Ω=0 at z
      rw [z,E] at M
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at M
      grind only)
    (fun u=>Fin.addCases (motive:=fun u=>g u.succ=0→∃ a,V u.succ a≠0)
      (fun u z=>by simpa only [V,Fin.cases_succ,Fin.addCases_left] using
        physical_covering_val_nonzero_of_weight_zero (pc u) (by simpa only [g,Fin.cases_succ,Fin.addCases_left] using z))
      (fun u z=>by simp only [g,Fin.cases_succ,Fin.addCases_right] at z;grind only) u) u
  have wl u : RealConverges (fun t=>wt t u) (g u) := Fin.cases (motive:=fun u=>RealConverges (fun t=>wt t u) (g u)) R0.wL
    (fun u=>Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t u.succ) (g u.succ))
      (fun u=>by simpa only [wt,g,Fin.cases_succ,Fin.addCases_left,RP,UB,C,pc,id] using Lρ _ _ ((pc u).weightL))
      (fun u=>by simpa only [wt,g,Fin.cases_succ,Fin.addCases_right] using limit_const (1:R)) u) u
  have vl u a : RealConverges (fun t=>wt t u*Proj t u a) (V u a) :=
    Fin.cases (motive:=fun u=>RealConverges (fun t=>wt t u*Proj t u a) (V u a)) (R0.xL a)
      (fun u=>Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t u.succ*Proj t u.succ a) (V u.succ a))
        (fun u=>by simpa only [wt,Proj,V,Fin.cases_succ,Fin.addCases_left,RP,UB,C,pc,id] using Lρ _ _ ((pc u).valL a))
        (fun u=>by simpa only [wt,Proj,V,Fin.cases_succ,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using Lρ _ _ (yl u a)) u) u
  let G := v (B.D e)
  let J0 := joinVectors P.W0 E5
  have ji : CoordinateIndependent J0 := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 Ei5 e5w
  have vs a j : dot (J0 j) (V a)=0 := Fin.addCases
    (motive:=fun j=>dot (J0 j) (V a)=0)
    (fun j=>by simpa only [J0,joinVectors,Fin.addCases_left] using vw a j)
    (fun j=>by simpa only [J0,joinVectors,Fin.addCases_right] using ve a j) j
  have ew u : dot (E u) G=0 := Fin.addCases (motive:=fun u=>dot (E u) G=0)
    (fun u=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_left,G]
      using B.ed i u.succ e)
    (fun _=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right,G]
      using de) u
  have gw j : dot (P.W0 j) G=0 := geom.2.1 _ (B.dm e) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm e)) j
  have gn j : dot (J0 j) G=0 := Fin.addCases (motive:=fun j=>dot (J0 j) G=0)
    (fun j=>by simpa only [J0,joinVectors,Fin.addCases_left] using gw j)
    (fun j=>by simpa only [J0,joinVectors,Fin.addCases_right] using orth _ _ ew (fun k l=>B.ed (I k) l.succ e)) j
  let iw := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (B.D e)) 0
  have iwL : RealConverges iw 0 := B.dz e ▸ P.iw _ (B.dm e)
  have yp u : dot G (y u)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t (B.D e)) (fun t=>Z t (B.F u))
      iw _ _ K (fun _=>le_of_lt (compact_weight_positive _ _)) iwL (P.iv _ (B.dm e)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm e) (B.fm u) (B.df e u))
  have cp k : dot G (pc k).val≤0 := by
    rw [dot_comm]
    exact normalized_relative_pair_score_nonpositive _ (fun t=>RP t k) (fun t=>Z (ρ t) (B.D e))
      (fun t=>compactSiteWeight (fun _ : Fin 1=>RP t k) 0) (fun t=>iw (ρ t))
      K (pc k).weight 0 (pc k).val G
      (covering_simplex_external_relative ((pc k).rebase ρ rs) _ (B.dm e) (B.da e (I k)))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (Lρ _ _ (pc k).weightL) (Lρ _ _ iwL) (by rw [AwgnFieldToolkit.mul_zero])
      (fun u=>Lρ _ _ ((pc k).valL u)) (fun u=>Lρ _ _ (P.iv _ (B.dm e) u))
  have gv a : dot G (V a)≤0 := Fin.cases (motive:=fun a=>dot G (V a)≤0) (R0.xD e ed)
    (fun a=>Fin.addCases (motive:=fun a=>dot G (V a.succ)≤0)
      (fun a=>by simpa only [V,Fin.cases_succ,Fin.addCases_left] using cp a)
      (fun a=>by simpa only [V,Fin.cases_succ,Fin.addCases_right] using yp a) a) a
  obtain ⟨z,b,count,J,L,Ji,Li,Jz,Lp,cover⟩ := split_nonnegative_family_weights g gp
  rcases compact_plane_with_one_guard_routes count J0 ji G dp gn Raw Proj K wt g V vs gv wp nz wl vl rel J Ji Jz L Li Lp with done|step
  · apply Or.inl
    let ar' : Fin 3→Nat := Fin.cases (((B.k i+1)+1)-1) (fun u=>B.k (I u))
    have qe u : ar' u+1=ar u := Fin.cases (motive:=fun u=>ar' u+1=ar u)
      (by dsimp [ar',ar]) (fun _=>rfl) u
    let T := fun u (a : Fin (ar' u+1))=>Fin.cast (qe u) a
    let AT := fun u a=>AA u (T u a)
    let LT := fun t u a=>lam t u (T u a)
    have ltm t u : finSum (LT t u)=1 := (cast_fin_sum (qe u) (lam t u)).trans (lm t u)
    let XT : Nat→Fin (3+f)→Fin (n+6)→R := fun t=>Fin.addCases
      (fun u=>coordinates (fun a=>Z (ρ t) (AT u a)) (LT t u)) (fun u=>Z (ρ t) (B.F u))
    have Xeq : XT=X := by
      funext t u
      refine Fin.addCases (motive:=fun u=>XT t u=X t u) ?_ ?_ u
      · intro u
        simp only [XT,X,Fin.addCases_left]
        funext a
        exact cast_fin_sum (qe u) (fun z=>lam t u z*Z (ρ t) (AA u z) a)
      · intro u; simp only [XT,X,Fin.addCases_right]
    have d₀ : HasTargetDotEdges (2+f) Raw := by
      have e₀ := target_dot_edges_injective_lift Raw L Li done
      simpa only [count,Nat.add_sub_cancel] using e₀
    have e₁ := (target_edges_cardinality_cast eqn X).mp (by
      have e' : (fun t u=>X t (Fin.cast eqn u))=Raw := by funext t u;exact (congrFun (xe t) u).symm
      rw [e'];exact d₀)
    exact ⟨⟨ρ,rs,ar',AT,(fun u a=>aa u (T u a)),(fun u v e a b=>dd u v e (T u a) (T v b)),
      (fun u a b=>Ne.symm (af b u (T u a))),LT,(fun t u a=>lp t u (T u a)),ltm,by change HasTargetDotEdges (2+f) XT; rw [Xeq];exact e₁⟩⟩
  · exact Or.inr ⟨rel,z,b,count,J,L,Ji,Li,Jz,Lp,cover,step⟩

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
