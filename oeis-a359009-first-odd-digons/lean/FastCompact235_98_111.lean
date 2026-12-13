import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_98_111
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(211,444),(212,446),(213,447),(214,448),(215,449),(216,450),(217,451),(218,452),(219,453),(220,454),(221,455),(222,456),(223,457)],[(211,445),(212,446),(213,447),(214,448),(215,449),(216,450),(217,451),(218,452),(219,453),(220,454),(221,455),(222,456)],[(212,446),(213,447),(214,448),(215,449),(216,450),(217,451),(218,452),(219,453),(220,454),(221,455)],[(213,447),(214,448),(215,449),(216,450),(217,451),(218,452),(219,453),(220,454)],[(214,448),(215,449),(216,450),(217,451),(218,452),(219,453)],[(215,449),(216,450),(217,451),(218,452)],[(216,450),(217,451)]]
theorem count : dataRows.length=7 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 98 111 dataRows=true := by decide +kernel
end A359009.FastCompact235_98_111
