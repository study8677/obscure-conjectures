import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_60_97
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(160,392),(167,395),(179,402),(187,414),(193,422),(197,428),(199,432)],[(161,393),(169,396),(181,404),(189,416),(194,424),(198,429)],[(163,394),(172,398),(183,407),(190,418),(195,425),(197,430)],[(164,395),(174,399),(184,409),(191,419),(196,426)],[(165,396),(175,400),(185,410),(191,420),(195,426)],[(166,397),(175,401),(185,410),(191,420),(194,426)],[(167,398),(176,402),(185,411),(191,420),(193,426)],[(168,399),(177,403),(186,412),(192,421)],[(169,400),(178,404),(186,413),(191,421)],[(170,401),(179,405),(187,414),(190,422)],[(171,402),(180,406),(188,415),(189,423)],[(172,403),(180,407),(187,415),(188,422)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 60 97 dataRows=true := by decide +kernel
end A359009.FastCompact235_60_97
