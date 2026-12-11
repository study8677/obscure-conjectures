import AWGNTenthWeightedFourPairsSingletonSixResidual
import AWGNTwelfthFirstMixedGuardHeadHistory
import AWGNTwelfthRankFourGuardFamilyPacket
import AWGNThreeGroupSubtargetWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def HistoricalCompactOn.twiceActivatedLineOpposition {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {I : Fin 2→Fin B.q}
    (e : Fin B.b)
    {act : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (appendReservedOwner (B.activatesOneSites i d) (B.D e))
      (joinVectors (B.activatesOneProbes i d) (fun _ : Fin 1=>v (B.D e)))}
    {σ : Nat→Nat} (R0 : HistoricalCompactOn act P.W0 ω v σ)
    : Prop :=
    let ρ := fun t=>act.σ (σ t)
    let C := fun u=>B.A (I u)
    let pc := fun u=>(P.cov (I u)).pk
    let UA := fun t=>coordinates (fun u=>Z (ρ t) (appendReservedOwner (B.activatesOneSites i d) (B.D e) u)) (act.θ (σ t))
    let UB := fun t u=>coordinates (fun a=>Z (ρ t) (C u a)) ((pc u).α (ρ t))
    let Raw : Nat→Fin ((2+f)+1)→Fin (n+6)→R := fun t=>Fin.cases (UA t) (Fin.addCases (UB t) (fun u=>Z (ρ t) (B.F u)))
    let xP := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (R0.block.p u)) (R0.block.hp t) (UA t)
    let RP := fun t k=>orthogonalResidual (fun a=>P.W (ρ t) ((pc k).p a)) ((pc k).h (ρ t)) (UB t k)
    let Proj : Nat→Fin ((2+f)+1)→Fin (n+6)→R := fun t=>Fin.cases (xP t) (Fin.addCases (RP t) (fun u=>Z (ρ t) (B.F u)))
    let g : Fin ((2+f)+1)→R := Fin.cases R0.weight (Fin.addCases (fun u=>(pc u).weight) (fun _ : Fin f=>1))
    let V : Fin ((2+f)+1)→Fin (n+6)→R := Fin.cases R0.val (Fin.addCases (fun u=>(pc u).val) y)
    ((∀ a b,a≠b→RelativeScoreTail (fun t=>dot (Raw t a) (Raw t b)) (fun t=>dot (Proj t a) (Proj t b)) K) ∧
      ∃ a b,a≠b ∧ g a=0 ∧ g b=0 ∧ (∃ r:R,0<r ∧ ∀ j,V a j+r*V b j=0) ∧
        (∀ l,l≠a→l≠b→0<g l ∧ V l=(fun _=>0)))

set_option maxHeartbeats 27000000 in
theorem HistoricalCompactOn.rank_three_twice_activated_line_routes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {I : Fin 2→Fin B.q}
    (e : Fin B.b)
    {act : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (appendReservedOwner (B.activatesOneSites i d) (B.D e))
      (joinVectors (B.activatesOneProbes i d) (fun _ : Fin 1=>v (B.D e)))}
    {σ : Nat→Nat} (R0 : HistoricalCompactOn act P.W0 ω v σ) (ss : StrictSteps σ)
    (ii : Function.Injective I) (ni : ∀ k,I k≠i)
    (rank : B.k i+(B.k (I 0)+B.k (I 1))=3)
    (ei : CoordinateIndependent (joinVectors (B.activatesOneProbes i d) (fun _ : Fin 1=>v (B.D e))))
    (ew : ∀ a b,dot (P.W0 a) (joinVectors (B.activatesOneProbes i d) (fun _ : Fin 1=>v (B.D e)) b)=0)
    (guardOr : ∀ u,(dot (v (B.D d)) (P.cov (I u)).pk.val=0) ∧ dot (v (B.D e)) (P.cov (I u)).pk.val=0)
    (guardY : ∀ u,dot (v (B.D d)) (y u)=0 ∧ dot (v (B.D e)) (y u)=0)
    (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a)) :
    let ρ := fun t=>act.σ (σ t)
    let C := fun u=>B.A (I u)
    let pc := fun u=>(P.cov (I u)).pk
    let UA := fun t=>coordinates (fun u=>Z (ρ t) (appendReservedOwner (B.activatesOneSites i d) (B.D e) u)) (act.θ (σ t))
    let UB := fun t u=>coordinates (fun a=>Z (ρ t) (C u a)) ((pc u).α (ρ t))
    let _Raw : Nat→Fin ((2+f)+1)→Fin (n+6)→R := fun t=>Fin.cases (UA t) (Fin.addCases (UB t) (fun u=>Z (ρ t) (B.F u)))
    let xP := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (R0.block.p u)) (R0.block.hp t) (UA t)
    let RP := fun t k=>orthogonalResidual (fun a=>P.W (ρ t) ((pc k).p a)) ((pc k).h (ρ t)) (UB t k)
    let _Proj : Nat→Fin ((2+f)+1)→Fin (n+6)→R := fun t=>Fin.cases (xP t) (Fin.addCases (RP t) (fun u=>Z (ρ t) (B.F u)))
    let _g : Fin ((2+f)+1)→R := Fin.cases R0.weight (Fin.addCases (fun u=>(pc u).weight) (fun _ : Fin f=>1))
    let _V : Fin ((2+f)+1)→Fin (n+6)→R := Fin.cases R0.val (Fin.addCases (fun u=>(pc u).val) y)
    Nonempty (ThreeGroupSubtargetWitness (fun D=>D∈base) Z B.F) ∨
    R0.twiceActivatedLineOpposition (y:=y) (I:=I) e := by
  intro ρ C pc UA UB Raw xP RP Proj g V
  classical
  let good := fun D=>D∈base
  let A₀ := B.activatesOneSites i d
  let E₀ := B.activatesOneProbes i d
  let A := appendReservedOwner A₀ (B.D e)
  let E := joinVectors E₀ (fun _ : Fin 1=>v (B.D e))
  have ms u : A u∈base := Fin.addCases (motive:=fun u=>A u∈base)
    (fun u=>by simpa only [A,A₀,append_reserved_owner_left] using
      (Fin.addCases (motive:=fun u=>B.activatesOneSites i d u∈base)
        (fun u=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using B.am i u)
        (fun _=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using B.dm d) u))
    (fun _=>by simpa only [A,append_reserved_owner_right] using B.dm e) u
  have fs u v : B.F u≠A v := Fin.addCases (motive:=fun v=>B.F u≠A v)
    (fun v=>by simpa only [A,A₀,append_reserved_owner_left] using
      (Fin.addCases (motive:=fun v=>B.F u≠B.activatesOneSites i d v)
        (fun a=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using B.fa u i a)
        (fun _=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using Ne.symm (B.df d u)) v))
    (fun _=>by simpa only [A,append_reserved_owner_right] using Ne.symm (B.df e u)) v
  have disA u a b : C u a≠A b := by
    refine Fin.addCases (motive:=fun b=>C u a≠A b) ?_ ?_ b
    · intro b
      simp only [A,A₀,append_reserved_owner_left]
      refine Fin.addCases (motive:=fun b=>C u a≠B.activatesOneSites i d b) ?_ ?_ b
      · intro k;simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using B.dis (I u) i (ni u) a k
      · intro k;simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d (I u) a)
    · intro b;simpa only [A,append_reserved_owner_right] using Ne.symm (B.da e (I u) a)
  have rs : StrictSteps ρ := strict_steps_compose_sequences act.σ σ act.ss ss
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
      (fun u=>by
        simp only [E,E₀,joinVectors,Fin.addCases_left]
        exact Fin.addCases (motive:=fun u=>dot (B.activatesOneProbes i d u) (v (C a b.succ))=0)
          (fun u=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_left]
            using B.ao i (I a) (Ne.symm (ni a)) u.succ b.succ)
          (fun _=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right,dot_comm]
            using B.ed (I a) b.succ d) u)
      (fun _=>by simpa only [E,joinVectors,Fin.addCases_right,dot_comm] using B.ed (I a) b.succ e) u
  let ED := joinVectors E D
  have EDi : CoordinateIndependent ED := AwgnFieldProjection.independent_orthogonal_join _ _ ei di
    (fun u b=>Fin.addCases (motive:=fun b=>dot (E u) (D b)=0)
      (fun b=>by simpa only [D,joinVectors,Fin.addCases_left,D0] using EM u 0 b)
      (fun b=>by simpa only [D,joinVectors,Fin.addCases_right,D1] using EM u 1 b) b)
  let size : (B.k i+1+1)+(B.k (I 0)+B.k (I 1))=5 := by omega
  let E5 := fun a : Fin 5=>ED (Fin.cast size.symm a)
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
    apply orth _ _ (fun k=>(dot_comm _ _).trans (ew a k))
    exact fun k l=>(dot_comm _ _).trans (tz a k l.succ)
  have vw a b : dot (P.W0 b) (V a)=0 := Fin.cases (motive:=fun a=>dot (P.W0 b) (V a)=0) (R0.orthW b)
    (fun a=>Fin.addCases (motive:=fun a=>dot (P.W0 b) (V a.succ)=0)
      (fun a=>by simpa only [V,Fin.cases_succ,Fin.addCases_left] using (pc a).Wval b)
      (fun a=>by simpa only [V,Fin.cases_succ,Fin.addCases_right] using geom.2.2 _ (B.fm a) _ (yl a) b) a) a
  let gi := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k i)=>⟨i,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have ep a k : dot (E a) (pc k).val=0 :=
    Fin.addCases (motive:=fun a=>dot (E a) (pc k).val=0)
      (fun a=>by
        simp only [E,E₀,joinVectors,Fin.addCases_left]
        exact Fin.addCases (motive:=fun a=>dot (B.activatesOneProbes i d a) (pc k).val=0)
          (fun a=>by simpa only [pc,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using gi.2.1 a (Fin.castAdd f (I k)))
          (fun _=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using (guardOr k).1) a)
      (fun _=>by simpa only [E,joinVectors,Fin.addCases_right] using (guardOr k).2) a
  have ey a k : dot (E a) (y k)=0 :=
    Fin.addCases (motive:=fun a=>dot (E a) (y k)=0)
      (fun a=>by
        simp only [E,E₀,joinVectors,Fin.addCases_left]
        exact Fin.addCases (motive:=fun a=>dot (B.activatesOneProbes i d a) (y k)=0)
          (fun a=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right,Fin.addCases_left] using gi.2.1 a (Fin.natAdd B.q k))
          (fun _=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using (guardY k).1) a)
      (fun _=>by simpa only [E,joinVectors,Fin.addCases_right] using (guardY k).2) a
  have ve a b : dot (E5 b) (V a)=0 := Fin.cases (motive:=fun a=>dot (E5 b) (V a)=0)
    (orth _ _ R0.orthE (fun k l=>R0.orthogonalPositiveCore (C k) (B.am (I k)) (B.az (I k)) (disA k) (B.l (I k)) (B.lp (I k)) (B.lz (I k)) l.succ))
    (fun a=>Fin.addCases (motive:=fun a=>dot (E5 b) (V a.succ)=0)
      (fun a=>by
        simp only [V,Fin.cases_succ,Fin.addCases_left]
        exact orth _ _ (fun k=>ep k a)
          (fun k l=>by simpa only [C,pc,Fin.addCases_left] using (gg k).2.1 l (Fin.castAdd f (I a))))
      (fun a=>by
        simp only [V,Fin.cases_succ,Fin.addCases_right]
        exact orth _ _ (fun k=>ey k a)
          (fun k l=>by simpa only [C,Fin.addCases_right] using (gg k).2.1 l (Fin.natAdd B.q a))) a) a
  let ar : Fin 3→Nat := Fin.cases (((B.k i+1)+1)+1) (fun u=>B.k (I u)+1)
  let AA : (u : Fin 3)→Fin (ar u)→CentroidBlock m :=
    Fin.cases (motive:=fun u=>Fin (ar u)→CentroidBlock m) A C
  let lam : Nat→(u : Fin 3)→Fin (ar u)→R := fun t=>
    Fin.cases (motive:=fun u=>Fin (ar u)→R) (act.θ (σ t)) (fun u=>(pc u).α (ρ t))
  let prep : ∀ u,PreparedBlockCrossBudget (fun t=>P.W (ρ t)) (fun t=>Z (ρ t)) P.o good (fun t=>s (ρ t)) K P.S
    (AA u) (fun t=>lam t u) := Fin.cases (motive:=fun u=>PreparedBlockCrossBudget _ _ P.o good _ K P.S (AA u) (fun t=>lam t u))
      R0.block (fun u=>((pc u).rebase ρ rs).asPrepared (fun t=>sp (ρ t)))
  have aa u : ∀ a,good (AA u a) := Fin.cases (motive:=fun u=>∀ a,good (AA u a)) ms (fun u=>B.am (I u)) u
  have dd u v (ne : u≠v) : ∀ a b,AA u a≠AA v b := by
    revert ne
    refine Fin.cases (motive:=fun u=>u≠v→∀ a b,AA u a≠AA v b) ?_ ?_ u
    · exact Fin.cases (motive:=fun v=>0≠v→∀ a b,AA 0 a≠AA v b)
        (fun h=>(h rfl).elim) (fun v _ a b=>Ne.symm (disA v b a)) v
    · intro u
      exact Fin.cases (motive:=fun v=>u.succ≠v→∀ a b,AA u.succ a≠AA v b)
        (fun _=>disA u) (fun v n=>B.dis _ _ (fun e=>n (congrArg Fin.succ (ii e)))) v
  have af u v : ∀ a,B.F u≠AA v a := Fin.cases (motive:=fun v=>∀ a,B.F u≠AA v a)
    (fs u) (fun v=>B.fa u (I v)) v
  have lp t u : ∀ a,0≤lam t u a := Fin.cases (motive:=fun u=>∀ a,0≤lam t u a)
    (fun a=>le_of_lt (act.tp (σ t) a)) (fun u a=>le_of_lt ((pc u).ap (ρ t) a)) u
  have lm t u : finSum (lam t u)=1 := Fin.cases (motive:=fun u=>finSum (lam t u)=1)
    (act.tm (σ t)) (fun u=>(pc u).am (ρ t)) u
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
  have Ω0 : 0≤R0.weight := limit_preserves_le _ _ _ _ (limit_const 0) R0.limW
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
      have E : R0.val=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>h ⟨a,e⟩))
      have M := R0.mass
      change R0.weight=0 at z
      rw [z,E] at M
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at M
      grind only)
    (fun u=>Fin.addCases (motive:=fun u=>g u.succ=0→∃ a,V u.succ a≠0)
      (fun u z=>by simpa only [V,Fin.cases_succ,Fin.addCases_left] using
        physical_covering_val_nonzero_of_weight_zero (pc u) (by simpa only [g,Fin.cases_succ,Fin.addCases_left] using z))
      (fun u z=>by simp only [g,Fin.cases_succ,Fin.addCases_right] at z;grind only) u) u
  have wl u : RealConverges (fun t=>wt t u) (g u) := Fin.cases (motive:=fun u=>RealConverges (fun t=>wt t u) (g u)) R0.limW
    (fun u=>Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t u.succ) (g u.succ))
      (fun u=>by simpa only [wt,g,Fin.cases_succ,Fin.addCases_left,RP,UB,C,pc,id] using Lρ _ _ ((pc u).weightL))
      (fun u=>by simpa only [wt,g,Fin.cases_succ,Fin.addCases_right] using limit_const (1:R)) u) u
  have vl u a : RealConverges (fun t=>wt t u*Proj t u a) (V u a) :=
    Fin.cases (motive:=fun u=>RealConverges (fun t=>wt t u*Proj t u a) (V u a)) (R0.limV a)
      (fun u=>Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t u.succ*Proj t u.succ a) (V u.succ a))
        (fun u=>by simpa only [wt,Proj,V,Fin.cases_succ,Fin.addCases_left,RP,UB,C,pc,id] using Lρ _ _ ((pc u).valL a))
        (fun u=>by simpa only [wt,Proj,V,Fin.cases_succ,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using Lρ _ _ (yl u a)) u) u
  rcases post_merge_rank_one_all_routes_six Raw Proj K wt g V P.W0 E5 geom.1 Ei5 e5w vw ve
    (by omega) wp gp nz wl vl rel with done|step
  · apply Or.inl
    let ar' : Fin 3→Nat := Fin.cases ((((B.k i+1)+1)+1)-1) (fun u=>B.k (I u))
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
    have e := (target_edges_cardinality_cast eqn X).mp (by
      have e' : (fun t u=>X t (Fin.cast eqn u))=Raw := by funext t u;exact (congrFun (xe t) u).symm
      rw [e'];exact done)
    exact ⟨⟨ρ,rs,ar',AT,(fun u a=>aa u (T u a)),(fun u v e a b=>dd u v e (T u a) (T v b)),
      (fun u a b=>Ne.symm (af b u (T u a))),LT,(fun t u a=>lp t u (T u a)),ltm,by change HasTargetDotEdges (2+f) XT; rw [Xeq];exact e⟩⟩
  · exact Or.inr ⟨rel,step⟩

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
