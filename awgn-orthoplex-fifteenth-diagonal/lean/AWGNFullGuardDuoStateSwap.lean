import AWGNFullGuardDuoState

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)

def fullGuardDuoFlip (i : Fin 2) : Fin 2 := ⟨1-i.val,by have h:=i.isLt;omega⟩

theorem fullGuardDuoFlip_injective : Function.Injective fullGuardDuoFlip := by
  intro i j e
  have h := congrArg Fin.val e
  change 1-i.val=1-j.val at h
  have i0:=i.isLt
  have j0:=j.isLt
  exact Fin.ext (by omega)

theorem fullGuardDuoFlip_zero : fullGuardDuoFlip 0=1 := rfl
theorem fullGuardDuoFlip_one : fullGuardDuoFlip 1=0 := rfl

def FullGuardDuoState.flip {m n f b : Nat}
    {W : Nat→Fin n→Fin (n+6)→R} {Z : Nat→CentroidBlock m→Fin (n+6)→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {W0 : Fin n→Fin (n+6)→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+6)→R}
    (P : FullGuardDuoState (b:=b) fr W0 ω v F y) :
    FullGuardDuoState (b:=b) fr W0 ω v F y where
  τ := P.τ
  ss := P.ss
  ar i := P.ar (fullGuardDuoFlip i)
  apos i := P.apos (fullGuardDuoFlip i)
  nr i := P.nr (fullGuardDuoFlip i)
  A i := P.A (fullGuardDuoFlip i)
  E i := P.E (fullGuardDuoFlip i)
  P i := P.P (fullGuardDuoFlip i)
  hist i := P.hist (fullGuardDuoFlip i)
  ag i := P.ag (fullGuardDuoFlip i)
  ai i := P.ai (fullGuardDuoFlip i)
  aa i j ne := P.aa _ _ (fun h=>ne (fullGuardDuoFlip_injective h))
  fa j i := P.fa j (fullGuardDuoFlip i)
  EI i := P.EI (fullGuardDuoFlip i)
  EW i := P.EW (fullGuardDuoFlip i)
  EE i j ne := P.EE _ _ (fun h=>ne (fullGuardDuoFlip_injective h))
  EY i := P.EY (fullGuardDuoFlip i)
  D := P.D
  dg := P.dg
  dz := P.dz
  di := P.di
  da k i := P.da k (fullGuardDuoFlip i)
  df := P.df
  DD := P.DD
  off := P.off
  DV := P.DV
  ED i := P.ED (fullGuardDuoFlip i)
  dim := by
    rw [fullGuardDuoFlip_zero,fullGuardDuoFlip_one,Nat.add_comm (P.nr 1)]
    exact P.dim
end AwgnCompletion

open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
