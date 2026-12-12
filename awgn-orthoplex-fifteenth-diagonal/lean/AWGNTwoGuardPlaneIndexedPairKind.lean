import AWGNTwoGuardPlanePairKind
import AWGNFourPlaneCircuitRestrict
import AWGNFourteenthRankThreeTwoCoversOneGuardSecondaryPairKind

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 19000000 in
theorem two_guard_plane_indexed_pair_kind {n f : Nat}
    (N : Fin (n+5)→Fin (n+7)→R) (Ni : CoordinateIndependent N)
    (p g : Fin 2→Fin (n+7)→R) (w : Fin 2→R) (y : Fin f→Fin (n+7)→R)
    (gI : CoordinateIndependent g) (gN : ∀ a b,dot (N a) (g b)=0)
    (pN : ∀ a b,dot (N a) (p b)=0) (pn : ∀ b,w b=0→∃ a,p b a≠0)
    (J : Fin 2→Fin (2+(2+f))) (Ji : Function.Injective J) (c : Fin 2→R) (cp : ∀ a,0<c a) :
    let V : Fin (2+(2+f))→Fin (n+7)→R := Fin.addCases p (Fin.addCases g y)
    let wgt : Fin (2+(2+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin 2=>(0:R)) (fun _ : Fin f=>1))
    (∀ i,wgt (J i)=0) → coordinates (fun i=>V (J i)) c=(fun _=>0) →
    (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0) →
    ∃ t z : Fin 2,w t=0 ∧ ∃ r : R,0<r ∧ (∀ a,p t a+r*g z a=0) ∧
      (∀ a,a≠t→dot (g z) (p a)=0) ∧ (∀ a,a≠z→dot (g z) (g a)=0) ∧
      (∀ a,dot (g z) (y a)=0) := by
  intro V wgt iz' cz ort
  let A : Fin 4→Fin (n+7)→R := Fin.addCases (motive:=fun _ : Fin (2+2)=>Fin (n+7)→R) p g
  let wA : Fin 4→R := Fin.addCases (motive:=fun _ : Fin (2+2)=>R) w (fun _ : Fin 2=>0)
  let U : Fin 4→Fin (2+(2+f)) := Fin.addCases (motive:=fun _ : Fin (2+2)=>Fin (2+(2+f)))
    (Fin.castAdd (2+f)) (fun a=>Fin.natAdd 2 (Fin.castAdd f a))
  have Ua a : V (U a)=A a := Fin.addCases (motive:=fun a=>V (U a)=A a)
    (fun (a : Fin 2)=>by simp only [U,V,A,Fin.addCases_left])
    (fun (a : Fin 2)=>by simp only [U,V,A,Fin.addCases_right,Fin.addCases_left]) a
  have Uw a : wgt (U a)=wA a := Fin.addCases (motive:=fun a=>wgt (U a)=wA a)
    (fun (a : Fin 2)=>by simp only [U,wgt,wA,Fin.addCases_left])
    (fun (a : Fin 2)=>by simp only [U,wgt,wA,Fin.addCases_right,Fin.addCases_left]) a
  have pre i : wgt i=0→∃ a,i=U a :=
    Fin.addCases (motive:=fun i=>wgt i=0→∃ a,i=U a)
      (fun a _=>⟨Fin.castAdd 2 a,by simp only [U,Fin.addCases_left]⟩)
      (fun aa=>Fin.addCases (motive:=fun a=>wgt (Fin.natAdd 2 a)=0→∃ b,Fin.natAdd 2 a=U b)
        (fun a _=>⟨Fin.natAdd 2 a,by simp only [U,Fin.addCases_right]⟩) (fun a e=>by simp only [wgt,Fin.addCases_right] at e;grind only) aa) i
  obtain ⟨a,aa⟩ := pre (J 0) (iz' 0)
  obtain ⟨b,bb⟩ := pre (J 1) (iz' 1)
  have ne : a≠b := fun h=>(by decide : (0:Fin 2)≠1) (Ji (aa.trans ((congrArg U h).trans bb.symm)))
  have vu a : (U a).val=a.val := Fin.addCases (motive:=fun a=>(U a).val=a.val)
    (fun (a : Fin 2)=>by simp only [U,Fin.addCases_left];rfl)
    (fun (a : Fin 2)=>by simp only [U,Fin.addCases_right];rfl) a
  have ui : Function.Injective U := by
    intro a b e
    have h : (U a).val=(U b).val := congrArg Fin.val e
    exact Fin.ext ((vu a).symm.trans (h.trans (vu b)))
  obtain ⟨r,rp,rel⟩ := positive_two_support_opposed_ratio (fun a=>V (J a)) c cp cz
  have outs t (e0 : t≠U a) (e1 : t≠U b) j : dot (V (J j)) (V t)=0 := by
    have h z : J z≠t := by
      rcases (by decide : ∀ z : Fin 2,z=0∨z=1) z with rfl|rfl
      · exact fun e=>e0 (e.symm.trans aa)
      · exact fun e=>e1 (e.symm.trans bb)
    exact ort t h j
  have ex (z : Fin 4) (za : z≠a) (zb : z≠b) : dot (A a) (A z)=0 ∧ dot (A b) (A z)=0 := by
    exact ⟨by simpa only [aa,Ua] using outs (U z) (fun e=>za (ui e)) (fun e=>zb (ui e)) 0,
      by simpa only [bb,Ua] using outs (U z) (fun e=>za (ui e)) (fun e=>zb (ui e)) 1⟩
  have fyf z : dot (A a) (y z)=0 ∧ dot (A b) (y z)=0 := by
    have fo i : Fin.natAdd 2 (Fin.natAdd 2 z)≠U i := by
      intro e
      have h := congrArg (fun a : Fin (2+(2+f))=>a.val) e
      rw [vu] at h
      change 2+(2+z.val)=i.val at h
      have n:=i.isLt
      omega
    exact ⟨by simpa only [aa,Ua,V,Fin.addCases_right] using outs _ (fo a) (fo b) 0,
      by simpa only [bb,Ua,V,Fin.addCases_right] using outs _ (fo a) (fo b) 1⟩
  exact two_guard_plane_pair_kind N Ni p g w y
    gI gN pN pn
    ⟨a,b,ne,by simpa only [aa,Uw] using iz' 0,by simpa only [bb,Uw] using iz' 1,
      r,rp,by simpa only [aa,bb,Ua] using rel,ex,fyf⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
