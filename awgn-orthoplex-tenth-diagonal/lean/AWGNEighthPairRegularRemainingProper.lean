import AWGNPairRegularHistoricalPhysicalPacket
import AWGNPairRegularLastLabelOrder

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt div_mul_cancel)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem eighth_pair_regular_second_proper_closes {m n r b k : Nat}
    (size : r+b=3) (rp : 0<r)
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WI : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (B : Fin 3→CentroidBlock m) (F : Fin (k+1)→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (inj : Function.Injective (pairRegularSites A B))
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (covers : ∀ i,(∀ j,o i≠pairRegularSites A B j)→∃ j,o i=F j)
    (S : Fin r→Fin 3) (T : Fin b→Fin 3) (Si : Function.Injective S) (Ti : Function.Injective T)
    (part : ∀ i,(∃ j,i=S j) ∨ ∃ j,i=T j) (dis : ∀ i j,S i≠T j)
    (s w q LA : Nat→R) (α α' : Nat→Fin 2→R) (β βhat : Nat→Fin 3→R)
    (K H Q R0 G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q R0 G)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (qp : ∀ t,0<q t) (am : ∀ t,finSum (α t)=1)
    (αp' : ∀ t i,0<α' t i) (lo : ∀ t i,α t i≤2*α' t i) (hi : ∀ t i,α' t i≤2*α t i)
    (β0 : ∀ t i,0≤β t i) (bp : ∀ t i,0<βhat t i) (ble : ∀ t i,β t i≤βhat t i)
    (bE : ∀ t i,βhat t (S i)=β t (S i)) (mask : ∀ t i,(∀ j,S j≠i)→β t i=0)
    (D aDef : Fin 3→R) (Dp : ∀ i,0<D i)
    (LA0 : ∀ t,0≤LA t) (major : ∀ t i,centroidRawProfile (Z t (A i))≤LA t*α t i)
    (shr : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (sL : RealConverges s 0) (wL : RealConverges w 0) (qL : RealConverges q 0)
    (a x y : Fin (n+4)→R) (v : Fin 3→Fin (n+4)→R) (VInd : CoordinateIndependent v)
    (vW : ∀ i j,dot (W0 i) (v j)=0)
    (E : Fin (r+1)→Fin (n+4)→R) (EI : CoordinateIndependent E) (EW : ∀ i j,dot (W0 i) (E j)=0)
    (ET : ∀ i j,dot (E i) (v (T j))=0) (E0 : ∀ j,E 0 j=a j/dot a a) (ES : ∀ i,E i.succ=v (S i))
    (f : Fin (k+1)→Fin (n+4)→R) (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fW : ∀ i j,dot (W0 i) (f j)=0) (fE : ∀ i j,dot (E i) (f j)=0)
    (c : Fin b→R) (c0 : ∀ i,0≤c i) (cz : ∃ i,c i=0) (yp : 0<dot y y)
    (sep : ∀ i j,c i=0→0<c j→dot (v (T i)) (v (T j))=0)
    (recv : ∀ i,0<c i→∀ j,dot (v (T i)) (f j)=0)
    (ant : y=(fun j=> -(coordinates (fun i=>v (T i)) c j))) :
    let hw := fr.2.2.2.2.2.2.2.1
    let AA := fun t i=>Z t (A i)
    let BB := fun t i=>Z t (B i)
    let src := pairRegularSites A B
    let N := fun t=>finSum (pairRegularSites (α' t) (β t))
    let g := fun t=>w t*N t
    let raw := fun t i=>pairRegularSites (α' t) (β t) i/N t
    let U := fun t=>coordinates (fun i=>Z t (src i)) (raw t)
    let z := fun t i=>compactSiteWeight (fun _ : Fin 1=>BB t i) 0
    normalizedPhysicalPairPacket W hw AA s α w a x →
    (∀ i,RealConverges (fun t=>z t i) 0) →
    (∀ i j,RealConverges (fun t=>z t i*BB t i j) (v i j)) →
    (∀ i,RealConverges (fun t=>w t*βhat t i/z t i) (D i)) →
    (∀ j,RealConverges (fun t=>w t*z t j*(K-dot (coordinates (AA t) (α t)) (BB t j))) (aDef j)) →
    (∀ j,RealConverges (fun t=>q t*orthogonalResidual (W t) (hw t) (U t) j) (y j)) →
    RealConverges (fun t=>g t/q t) 0 →
    (∀ i,RealConverges (fun t=>q t*z t (T i)*(K-dot (U t) (BB t (T i)))) (-(dot y (v (T i))))) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ θ : Nat→Fin 5→R,
      (∀ t i,0≤θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges (k+2) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (src i)) (θ t)) (fun i=>Z (σ t) (F i))) := by
  intro hw AA BB src N g raw U z PA zL vL βL AB yL gap yB
  let act := pairSupportIn S
  let mOld := fun i=>src (act i)
  obtain ⟨r1,b2,i,j,ne,ci,cj,tc,Cone⟩ := regular_nonzero_two_point_proper_support size rp
    (fun l=>v (T l)) y c c0 cz yp ant
  let mNew := B (T i)
  let mLast := B (T j)
  let Jmap : Fin ((2+r)+2)→Fin 5 := appendReservedOwner (appendReservedOwner act (pairRegularB (T i))) (pairRegularB (T j))
  let fullSrc : Fin ((2+r)+2)→CentroidBlock m := appendReservedOwner (appendReservedOwner mOld mNew) mLast
  have srcE l : fullSrc l=src (Jmap l) := by
    refine Fin.addCases (m:=(2+r)+1) (n:=1) (motive:=fun l=>fullSrc l=src (Jmap l)) ?_ ?_ l
    · intro l
      change appendReservedOwner (appendReservedOwner mOld mNew) mLast (Fin.castAdd 1 l)=
        src (appendReservedOwner (appendReservedOwner act (pairRegularB (T i))) (pairRegularB (T j)) (Fin.castAdd 1 l))
      rw [append_reserved_owner_left,append_reserved_owner_left]
      refine Fin.addCases (m:=2+r) (n:=1) (motive:=fun l=>appendReservedOwner mOld mNew l=src
        (appendReservedOwner act (pairRegularB (T i)) l)) ?_ ?_ l
      · intro l;simp only [append_reserved_owner_left,mOld]
      · intro l;simp only [append_reserved_owner_right,mNew,src,pairRegular_B]
    · intro l
      change appendReservedOwner (appendReservedOwner mOld mNew) mLast (Fin.natAdd ((2+r)+1) l)=
        src (appendReservedOwner (appendReservedOwner act (pairRegularB (T i))) (pairRegularB (T j)) (Fin.natAdd ((2+r)+1) l))
      simp only [append_reserved_owner_right,mLast,src,pairRegular_B]
  obtain ⟨jmix,jcover⟩ := pair_regular_reserve_label_order S T Si Ti part dis i j ne tc
  have sg l : good (src l) := by
    refine Fin.addCases (motive:=fun l=>good (src l)) ?_ ?_ l
    · intro i;change good (src (pairRegularA i));simpa only [src,pairRegular_A] using ag i
    · intro i;change good (src (pairRegularB i));simpa only [src,pairRegular_B] using bg i
  have fd i l : F i≠src l := by
    refine Fin.addCases (motive:=fun l=>F i≠src l) ?_ ?_ l
    · intro j;change F i≠src (pairRegularA j);simpa only [src,pairRegular_A] using fa i j
    · intro j;change F i≠src (pairRegularB j);simpa only [src,pairRegular_B] using fb i j
  have acap t i j : dot (AA t i) (BB t j)≤K := by
    apply fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (ag i) (bg j)
    intro H
    have eq : src (pairRegularA i)=src (pairRegularB j) := by simpa only [src,pairRegular_A,pairRegular_B] using H
    have V := congrArg Fin.val (inj eq)
    change i.val=2+j.val at V
    have I:=i.isLt
    omega
  have zp t i : 0<z t i := compact_weight_positive _ _
  have bN t i : z t i*centroidRawProfile (BB t i)=1 := compact_weight_profile_mass _ _
  have rz i : RealConverges (fun t=>s t/z t i) 0 := by
    have eq t : s t/z t i=s t*centroidRawProfile (BB t i) := by
      have I := div_mul_cancel (a:=s t) (show z t i≠0 by have P:=zp t i;grind only)
      have J := div_mul_cancel (a:=1) (show z t i≠0 by have P:=zp t i;grind only)
      have U := bN t i
      grind only
    simpa only [eq] using fr.1 _ (bg i)
  obtain ⟨ap,_,_,ra,δ,δp,δL,δr⟩ := PA
  obtain ⟨Np,hp,hm,sw,sn,room,ea,eb,Ueq,oldE,oldFree⟩ := pair_regular_historical_physical_packet AA BB S Si
    s w LA α α' β βhat z K D aDef v sp wp zp ap αp' am β0 bp ble bE mask lo hi Dp LA0 major shr
    acap AB wL zL vL ra rz βL bN
  let η := fun t i=>raw t (act i)
  let Pold := fun t i=>orthogonalResidual (W t) (hw t) (Z t (mOld i))
  have Xq t : (fun i=>Z t (src i))=pairRegularSites (AA t) (BB t) := by
    funext i
    refine Fin.addCases (motive:=fun i=>Z t (src i)=pairRegularSites (AA t) (BB t) i) ?_ ?_ i
    · intro i
      change Z t (src (pairRegularA i))=pairRegularSites (AA t) (BB t) (pairRegularA i)
      simp only [src,pairRegular_A,AA]
    · intro i
      change Z t (src (pairRegularB i))=pairRegularSites (AA t) (BB t) (pairRegularB i)
      simp only [src,pairRegular_B,BB]
  have Hmac t : coordinates (fun i=>Z t (mOld i)) (η t)=U t := by
    simpa only [←Xq] using Ueq t
  have PL (i : Fin 2) (t : Nat) : Pold t (pairRegularA i)=orthogonalResidual (W t) (hw t) (AA t i) := by
    simp only [Pold,mOld,src,act,pair_support_in_left,pairRegular_A,AA]
  have PR (i : Fin r) (t : Nat) : Pold t (pairRegularB i)=orthogonalResidual (W t) (hw t) (BB t (S i)) := by
    simp only [Pold,mOld,src,act,pair_support_in_right,pairRegular_B,BB]
  have vz i := raw_normal_compact_limit_preserved W W0 hw WI WL (fun t=>BB t (S i)) (fun t=>z t (S i))
    (v (S i)) (fun j=>vW j (S i)) (vL (S i))
  obtain ⟨Rows,RowL,RowRoom⟩ := pair_regular_prior_probe_rows Pold (fun t i=>z t (S i)) δ g w α α' η
    (fun j=>a j/dot a a) (fun i=>v (S i)) (fun i=>D (S i)) (fun t=>AwgnFieldToolkit.mul_pos (wp t) (Np t))
    wp hp ap αp' (fun t=>le_of_lt (δp t)) (fun t i=>zp t (S i)) (fun i=>Dp _) lo ea eb
    (fun j=>by simpa only [PL] using δL j) (fun i j=>by simpa only [PR] using vz i j)
    (fun i=>by obtain ⟨N,H⟩:=δr i;exact ⟨N,fun t ht=>(H t ht).2⟩)
  have EE : Fin.cases (motive:=fun _ : Fin (r+1)=>Fin (n+4)→R) (fun j=>a j/dot a a) (fun i=>v (S i))=E := by
    funext i
    exact Fin.cases (funext (fun j=>(E0 j).symm)) (fun i=>(ES i).symm) i
  let vNew := v (T i)
  let vLast := v (T j)
  let Head := joinVectors E (fun _ : Fin 1=>vNew)
  have independent_single (l : Fin b) : CoordinateIndependent (fun _ : Fin 1=>v (T l)) := by
    apply independent_injective_owner_subframe v VInd (fun _ : Fin 1=>T l)
    exact fun _ _ _=>Subsingleton.elim _ _
  have FI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ EI
    (independent_single i) (fun l _=>ET l i)
  have FW l z : dot (W0 l) (Head z)=0 := by
    refine Fin.addCases (motive:=fun z=>dot (W0 l) (Head z)=0) ?_ ?_ z
    · intro k;simpa only [Head,joinVectors,Fin.addCases_left] using EW l k
    · intro k;simpa only [Head,joinVectors,Fin.addCases_right] using vW l (T i)
  have FV l : dot (Head l) vLast=0 := by
    refine Fin.addCases (motive:=fun l=>dot (Head l) vLast=0) ?_ ?_ l
    · intro k;simpa only [Head,joinVectors,Fin.addCases_left] using ET k j
    · intro k
      rw [show Head (Fin.natAdd (r+1) k)=vNew by simp only [Head,joinVectors,Fin.addCases_right],dot_comm]
      exact sep j i cj ci
  have FF l j' : dot (Head l) (f j')=0 := by
    refine Fin.addCases (motive:=fun l=>dot (Head l) (f j')=0) ?_ ?_ l
    · intro k;simpa only [Head,joinVectors,Fin.addCases_left] using fE k j'
    · intro k;simpa only [Head,joinVectors,Fin.addCases_right] using recv i ci j'
  have mGood k : good (mOld k) := sg (act k)
  have mFar i k : F i≠mOld k := fd i (act k)
  have mCover k (h : ∀ j,o k≠fullSrc j) : ∃ j,o k=F j := by
    apply covers k
    intro l e
    obtain ⟨j,ej⟩ := jcover l
    have eq : fullSrc j=src l := (srcE j).trans (congrArg src ej)
    exact h j (e.trans eq.symm)
  obtain ⟨σ,ss,weights,pp,unit,edge⟩ := regular_partial_with_one_reserve_closed
    (h:=r+1) (by omega) (pairRegularA 0) W W0 WI WL E vNew vLast FI FW (fun k=>vW k (T j)) FV
    (independent_single j) Z o good mOld mNew mLast mGood (bg (T i)) (bg (T j))
    (fun k l e=>jmix (inj ((srcE k).symm.trans (e.trans (srcE l)))))
    F f fg mFar (fun k=>fb k (T i)) (fun k=>fb k (T j)) mCover fl fW FF s w q g N
    K H Q R0 G K0 fr sp wp (fun t=>AwgnFieldToolkit.mul_pos (wp t) (Np t)) qp Np (fun _=>rfl)
    sL qL sw sn gap η Rows hp hm RowRoom y (c i) (-(dot y vNew)) (-(dot y vLast)) ci Cone
    (fun k l=>by simpa only [←EE] using RowL k l) (vL (T i)) (vL (T j)) (zL (T i)) (zL (T j))
    (fun l=>by simpa only [Hmac] using yL l)
    (by simpa only [Hmac] using yB i) (by simpa only [Hmac] using yB j)
    room (fun k l ne=>by simpa only [←Xq] using oldE k l ne) (fun k=>by simpa only [←Xq] using oldFree k)
  let θ := fun t=>extendRegularWeight Jmap (weights t)
  have θ0 t i : 0≤θ t i := by
    obtain ⟨j,rfl⟩ := jcover i
    dsimp only [θ]
    rw [extend_regular_weight_at_active _ jmix]
    exact pp t j
  have θ1 t : finSum (θ t)=1 := by
    have He := extend_regular_weight_coordinates (d:=1) Jmap (weights t) (fun _ _=>1)
    have V := congrFun He 0
    have Q : finSum (θ t)=finSum (weights t) := by simpa only [θ,coordinates,Lean.Grind.Semiring.mul_one] using V
    exact Q.trans (unit t)
  refine ⟨σ,ss,θ,θ0,θ1,?_⟩
  have E t : coordinates (fun i=>Z (σ t) (src i)) (θ t)=coordinates (fun i=>Z (σ t) (fullSrc i)) (weights t) := by
    simpa only [srcE] using extend_regular_weight_coordinates Jmap (weights t) (fun i=>Z (σ t) (src i))
  simpa only [E] using edge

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
