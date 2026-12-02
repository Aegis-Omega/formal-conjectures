import HfinRowOneBlock00
import HfinRowOneBlock01
import HfinRowOneBlock02
import HfinRowOneBlock03
import HfinRowOneBlock04
import HfinRowOneBlock05
import HfinRowOneBlock06
import HfinRowOneBlock07
import HfinRowOneBlock08
import HfinRowOneBlock09
import HfinRowOneBlock10
import HfinRowOneBlock11
import HfinRowOneBlock12
import HfinRowOneBlock13
import HfinRowOneBlock14
import HfinRowOneBlock15
import HfinRowOneBlock16
import HfinRowOneBlock17
import HfinRowOneBlock18
import HfinRowOneBlock19
import HfinRowOneBlock20
import HfinRowOneBlock21
import HfinRowOneBlock22
import HfinRowOneBlock23
import HfinRowOneBlock24
import HfinRowOneBlock25
import HfinRowOneBlock26
import HfinRowOneBlock27
import HfinRowOneBlock28
import HfinRowOneBlock29

namespace AEGIS.Hfin1500RowOne
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def suffix29 := block29
theorem proof29 : residual 696 suffix29 = 1584658548539163 := check29
def suffix28 := block28 ++ suffix29
theorem proof28 : residual 672 suffix28 = 3506674745618074 := by
  rewrite [suffix28, residual_append, len28, check28]
  change 1922016197078911 + residual 696 suffix29 = 3506674745618074
  rewrite [proof29]
  decide +kernel
def suffix27 := block27 ++ suffix28
theorem proof27 : residual 648 suffix27 = 5510667504521909 := by
  rewrite [suffix27, residual_append, len27, check27]
  change 2003992758903835 + residual 672 suffix28 = 5510667504521909
  rewrite [proof28]
  decide +kernel
def suffix26 := block26 ++ suffix27
theorem proof26 : residual 624 suffix26 = 7207124652759166 := by
  rewrite [suffix26, residual_append, len26, check26]
  change 1696457148237257 + residual 648 suffix27 = 7207124652759166
  rewrite [proof27]
  decide +kernel
def suffix25 := block25 ++ suffix26
theorem proof25 : residual 600 suffix25 = 9207646057704596 := by
  rewrite [suffix25, residual_append, len25, check25]
  change 2000521404945430 + residual 624 suffix26 = 9207646057704596
  rewrite [proof26]
  decide +kernel
def suffix24 := block24 ++ suffix25
theorem proof24 : residual 576 suffix24 = 11538267939732461 := by
  rewrite [suffix24, residual_append, len24, check24]
  change 2330621882027865 + residual 600 suffix25 = 11538267939732461
  rewrite [proof25]
  decide +kernel
def suffix23 := block23 ++ suffix24
theorem proof23 : residual 552 suffix23 = 13373863247559667 := by
  rewrite [suffix23, residual_append, len23, check23]
  change 1835595307827206 + residual 576 suffix24 = 13373863247559667
  rewrite [proof24]
  decide +kernel
def suffix22 := block22 ++ suffix23
theorem proof22 : residual 528 suffix22 = 15432420914288208 := by
  rewrite [suffix22, residual_append, len22, check22]
  change 2058557666728541 + residual 552 suffix23 = 15432420914288208
  rewrite [proof23]
  decide +kernel
def suffix21 := block21 ++ suffix22
theorem proof21 : residual 504 suffix21 = 16836122565924599 := by
  rewrite [suffix21, residual_append, len21, check21]
  change 1403701651636391 + residual 528 suffix22 = 16836122565924599
  rewrite [proof22]
  decide +kernel
def suffix20 := block20 ++ suffix21
theorem proof20 : residual 480 suffix20 = 19079435605779216 := by
  rewrite [suffix20, residual_append, len20, check20]
  change 2243313039854617 + residual 504 suffix21 = 19079435605779216
  rewrite [proof21]
  decide +kernel
def suffix19 := block19 ++ suffix20
theorem proof19 : residual 456 suffix19 = 20607466266915220 := by
  rewrite [suffix19, residual_append, len19, check19]
  change 1528030661136004 + residual 480 suffix20 = 20607466266915220
  rewrite [proof20]
  decide +kernel
def suffix18 := block18 ++ suffix19
theorem proof18 : residual 432 suffix18 = 21985168545474813 := by
  rewrite [suffix18, residual_append, len18, check18]
  change 1377702278559593 + residual 456 suffix19 = 21985168545474813
  rewrite [proof19]
  decide +kernel
def suffix17 := block17 ++ suffix18
theorem proof17 : residual 408 suffix17 = 23563796174787830 := by
  rewrite [suffix17, residual_append, len17, check17]
  change 1578627629313017 + residual 432 suffix18 = 23563796174787830
  rewrite [proof18]
  decide +kernel
def suffix16 := block16 ++ suffix17
theorem proof16 : residual 384 suffix16 = 25308258831541658 := by
  rewrite [suffix16, residual_append, len16, check16]
  change 1744462656753828 + residual 408 suffix17 = 25308258831541658
  rewrite [proof17]
  decide +kernel
def suffix15 := block15 ++ suffix16
theorem proof15 : residual 360 suffix15 = 26916457927178492 := by
  rewrite [suffix15, residual_append, len15, check15]
  change 1608199095636834 + residual 384 suffix16 = 26916457927178492
  rewrite [proof16]
  decide +kernel
def suffix14 := block14 ++ suffix15
theorem proof14 : residual 336 suffix14 = 28870383260056992 := by
  rewrite [suffix14, residual_append, len14, check14]
  change 1953925332878500 + residual 360 suffix15 = 28870383260056992
  rewrite [proof15]
  decide +kernel
def suffix13 := block13 ++ suffix14
theorem proof13 : residual 312 suffix13 = 31092335085986666 := by
  rewrite [suffix13, residual_append, len13, check13]
  change 2221951825929674 + residual 336 suffix14 = 31092335085986666
  rewrite [proof14]
  decide +kernel
def suffix12 := block12 ++ suffix13
theorem proof12 : residual 288 suffix12 = 32859437125885740 := by
  rewrite [suffix12, residual_append, len12, check12]
  change 1767102039899074 + residual 312 suffix13 = 32859437125885740
  rewrite [proof13]
  decide +kernel
def suffix11 := block11 ++ suffix12
theorem proof11 : residual 264 suffix11 = 34685071521362449 := by
  rewrite [suffix11, residual_append, len11, check11]
  change 1825634395476709 + residual 288 suffix12 = 34685071521362449
  rewrite [proof12]
  decide +kernel
def suffix10 := block10 ++ suffix11
theorem proof10 : residual 240 suffix10 = 36508255076195944 := by
  rewrite [suffix10, residual_append, len10, check10]
  change 1823183554833495 + residual 264 suffix11 = 36508255076195944
  rewrite [proof11]
  decide +kernel
def suffix9 := block9 ++ suffix10
theorem proof9 : residual 216 suffix9 = 38339934801136957 := by
  rewrite [suffix9, residual_append, len9, check9]
  change 1831679724941013 + residual 240 suffix10 = 38339934801136957
  rewrite [proof10]
  decide +kernel
def suffix8 := block8 ++ suffix9
theorem proof8 : residual 192 suffix8 = 39721047043918663 := by
  rewrite [suffix8, residual_append, len8, check8]
  change 1381112242781706 + residual 216 suffix9 = 39721047043918663
  rewrite [proof9]
  decide +kernel
def suffix7 := block7 ++ suffix8
theorem proof7 : residual 168 suffix7 = 41239560832918898 := by
  rewrite [suffix7, residual_append, len7, check7]
  change 1518513789000235 + residual 192 suffix8 = 41239560832918898
  rewrite [proof8]
  decide +kernel
def suffix6 := block6 ++ suffix7
theorem proof6 : residual 144 suffix6 = 42981446428324971 := by
  rewrite [suffix6, residual_append, len6, check6]
  change 1741885595406073 + residual 168 suffix7 = 42981446428324971
  rewrite [proof7]
  decide +kernel
def suffix5 := block5 ++ suffix6
theorem proof5 : residual 120 suffix5 = 44675619334824316 := by
  rewrite [suffix5, residual_append, len5, check5]
  change 1694172906499345 + residual 144 suffix6 = 44675619334824316
  rewrite [proof6]
  decide +kernel
def suffix4 := block4 ++ suffix5
theorem proof4 : residual 96 suffix4 = 46293780511679289 := by
  rewrite [suffix4, residual_append, len4, check4]
  change 1618161176854973 + residual 120 suffix5 = 46293780511679289
  rewrite [proof5]
  decide +kernel
def suffix3 := block3 ++ suffix4
theorem proof3 : residual 72 suffix3 = 48125905559650193 := by
  rewrite [suffix3, residual_append, len3, check3]
  change 1832125047970904 + residual 96 suffix4 = 48125905559650193
  rewrite [proof4]
  decide +kernel
def suffix2 := block2 ++ suffix3
theorem proof2 : residual 48 suffix2 = 49979465952817118 := by
  rewrite [suffix2, residual_append, len2, check2]
  change 1853560393166925 + residual 72 suffix3 = 49979465952817118
  rewrite [proof3]
  decide +kernel
def suffix1 := block1 ++ suffix2
theorem proof1 : residual 24 suffix1 = 51499715765909754 := by
  rewrite [suffix1, residual_append, len1, check1]
  change 1520249813092636 + residual 48 suffix2 = 51499715765909754
  rewrite [proof2]
  decide +kernel
def suffix0 := block0 ++ suffix1
theorem proof0 : residual 0 suffix0 = 53573966123742146 := by
  rewrite [suffix0, residual_append, len0, check0]
  change 2074250357832392 + residual 24 suffix1 = 53573966123742146
  rewrite [proof1]
  decide +kernel
theorem row_one_exact : residual 0 suffix0 = 53573966123742146 := proof0
theorem row_one_checked : residual 0 suffix0 ≤ 66684703906832391 := by
  rw [row_one_exact]
  decide +kernel
end AEGIS.Hfin1500RowOne

#print axioms AEGIS.Hfin1500RowOne.row_one_exact
#print axioms AEGIS.Hfin1500RowOne.row_one_checked
