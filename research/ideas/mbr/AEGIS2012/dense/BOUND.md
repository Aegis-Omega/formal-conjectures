# Jedna potpisana suma s troškom reda $(\log b)^{7/6}$

Neka je $D$ proizvoljan dopustiv podatak tipa `New.Data P`. Pišemo
$L=\log b,\ Z=\exp(\log L/6),\ y=\log X_1,\ U=faLZ$.
U nastavku se isti $D$ koristi za trošak, izbor slika i ostatak. Na tim
podacima vrijedi $1\le y\le Z$ i $L\ge1$. Za $T=D.\mathrm{totalRemainder}$
pokazujemo

$$
mT\le 275U < 995faL^2 .
$$

Prva nejednakost ulazi u završni argument. Drugu zasebno provjerava
`strict_saving`. To je poređenje dviju gornjih ograda pri fiksnom ulazu.
O količini poništavanja za konkretni $T$ ne izvodi se tvrdnja o jednakosti.

## 1. Odakle se uklanja gubitak

U sklopu Leventa Alpögea koristimo arhimedski operator i njegove stvarne
lokalne faktore. U [tri promjene vanjskog izvora](PORT.patch) procjena
prvog faktora i lijepljenje koriste isti $\log f$ s obje strane.
Zasebno povećanje brojnika i smanjenje nazivnika unijelo bi višak
$L^{1/5}$. U procjeni visine zato se može koristiti $U/(mk)$.
Ime `squareBudget` sačuvano je radi kratke zakrpe. Njegovu vrijednost
određuje [nova definicija](LOCAL.patch), uključujući ondje gdje u starom
komentaru o algebarskom faktoru još stoji kvadrat.

Za nivo $N$ prethodni indeks oblika $N^{\ell(\varrho+2)}$ zadovoljava

$$
k\ell\le\dim(\mathrm{SourceForm})fa,\qquad
(\varrho+2)\log N\le k .
$$

Množenjem i skraćivanjem pozitivnog $k$ dobiva se doprinos najviše
$\dim(\mathrm{SourceForm})fa$. U [level_colength](proof/AegisLevelFeeV1.lean)
to je cijena $fa/\log N$ prije množenja s $\log N$.
Za ostale proste brojeve postoji majoranta $15fa\,\Lambda(p)/p$ do $X_1$.
Za svaki konačni skup korištenih indeksa vrijedi

$$
I=\sum_p\mathrm{levelFee}(p)\log p
\le fa\left(1+15\sum_{j\le X_1}\frac{\Lambda(j)}{j}\right)
\le fa(1+30y)\le31faZ .
$$

Zasebno zaokruživanje eksponenata i mlazovi koriste $\sqrt L$.
Za pomoćni indeks $c$ mogu se javiti $c,mc-1,mc+1$ i rezervno mjesto.
Nivo se plaća jednom izvan harmonijskog zbira. Odatle slijedi

$$
\sum_p\mathrm{thinAllowed}(p)\log p
\le 16fa\sqrt L\,y(1+y)+240faL\le U .
$$

Posljednja nejednakost koristi pune uslove veličine za $D$.
Samo $L\ge1$ i $y\le Z$ ne bi bili dovoljni. Te su procjene provedene
kroz determinante, cjelobrojnost i visinu istog preslikavanja.

## 2. Koja nejednakost preživljava sabiranje

Označimo ciljnu dimenziju sa $M$ i glavni član sa $H$. Pokrivač s
translatima $t$ ima $|t|\dim(\mathrm{SourceForm})\le 4LM$ i pokriva
dimenziju barem $(1-4/b^2)M$. Iz kratkih slika odaberemo istih $j>0$
linearno nezavisnih vektora za indeks $\delta$ i logaritamski kovolumen $c$.
Vrijedi $j\le M$ te

$$
\delta\le4LM\cdot31faZ,\quad
c\le j(H-mT+5U),\quad M(H-22U)\le c+2\delta.
$$

Iz toga [sixth_balance](proof/AegisSixthV1.lean) daje

$$
j\,mT+(M-j)(H+5U)\le (5+22+2\cdot4\cdot31)MU=275MU.
$$

Kako je $H\ge 275U$ i $M-j\ge0$, možemo oduzeti $(M-j)275U$ pa podijeliti
sa $j$. To dokazuje prvu nejednakost. Pojedinačni predznaci članova $T$
u ovom zaključku nisu potrebni. Zamjena $T$ sa $|T|$ ne slijedi iz računa.

## 3. Aritmetički signal i dva izbora skale

Za fiksan pomoćni prost broj $d$ stavimo
$\lambda_q(j)=\mathbf1_{j\equiv1\bmod q}\Lambda(j)(1-(j/d))$, gdje je
$(j/d)$ Legendreov simbol. Oznaka $R_q(x)$ znači točno

$$
\sum_{1\le j\le x}\lambda_q(j)(1/j-1/x)
-\frac{\log x}{\varphi(q)}-\Re G_q(1),
$$

gdje je $G_q$ funkcija `New.logDerivMean d q` iz izvornog modula
`New.Reduction.Zeros.PrimeError`. Neka su $A,B$ kardinalnosti
`aPlaces` i `bPlaces`, $B>0$. Konačni identitet daje

$$
m[B(R_q(x)-R_q(X_1))+A R_1(X_1)]\le275A\varphi(q)LZ .
$$

Koristimo $xR_q(X_1)\le1$, $-xR_1(X_1)\le1$ iz ocjene sekundarne skale,
$\sqrt x\le m$ i $A\le Bt$. Množenjem s $x/(mB)$ slijedi

$$
xR_q(x)\le275\varphi(q)tLZ\sqrt{x}+1+t.
$$

Ovdje je $t$ faktor gubitka na mjestima. U
[izboru mjesta](proof/AegisPlaceChoiceV1.lean) primarni rez ostaje
$y\ge x^{\varepsilon/6}-1$, $x^\varepsilon\le L\le x^\varepsilon+1$.
Druga skala $W'=x^{\eta/6}$ bira samo rijetki skup mjesta. Za svako
$0<\eta\le\varepsilon<1/100$ ovo daje $t=x^\eta$ za sve dovoljno velike
prirodne $x$. Za $q=18480$, svaki prost $d\equiv9239\bmod q$ i
$\beta\ge1/2+7\varepsilon/6+\eta$ slijedi
[prime_bound_dense](proof/AegisSixthSamplesV1.lean)

$$
xR_q(x)\le(1100\varphi(q)+2)x^\beta .
$$

Prag za $x$ može zavisiti od fiksiranih parametara.
[Završni modul](proof/AegisSixthRiemannV1.lean) za svaki $1/2<\beta<1$
bira $\varepsilon=\min\{(\beta-1/2)/(5/4),1/200\}$ i $\eta=\varepsilon/12$.

## 4. Od uzorka do cilja

Uzimamo $s=r^4$ i **$x=s+1$**. Postojeća lema
[node_interval](../../AegisObstructionV1.lean#L293) daje
$0<V(s)-[(s+1)R_q(s+1)+\mathrm{centre}]<\mathrm{density}$.
Na tim čvorovima $(s+1)^\beta\le2^\beta s^\beta$. To zatvara
`SampleInput` na tačnoj strani i mreži koju troši
[rh_of_samples](../../AegisMeshV1.lean#L255). Za dopunu između čvorova
jednostrana procjena drugog prirasta i $|s-n|^2\le216^2 n^{3/2}$ daju
trošak najviše $v\,216^2 n^{1/2}$ nakon dijeljenja s $n$.
Time je pokriven svaki $\beta>1/2$. Stari diskretni argument bira
pomoćni kvadratni obrt bez nula u traženom području, primjenjuje
`no_zero_of_cap` i simetriju. Njegovi detalji i porijeklo su u
[prvom dokazu](../../AEGIS1912/PAPER.md).

## 5. Jača simultana ocjena, zaseban dodatak

[Subpower](proof/AegisSubpowerV1.lean) za svaki $P$ tipa `New.Parameters`,
$0<\varepsilon<1/100$ i $c>275\varphi(q)$ bira jedan $D$ za svako
dovoljno veliko $n$. Istovremeno čuva gornji primarni rez, cijenu $275U$
i $A\le B\,t_P(n)$, uz

$$
K=100+99qd,\qquad t_P(n)=\exp(6K\sqrt{\log n\log\log n}),
\qquad nR_q(n)\le c\,t_P(n)n^{1/2+7\varepsilon/6}.
$$

[Izbor](proof/AegisSubpowerPlaceV1.lean) koristi $u=\log n$,
$z=\sqrt{u\log u}$, pomoćnu dimenziju $\lceil u/z\rceil$ i
$\log W'=Kz$. Kako je $6K\sqrt{\log u/u}\to0$, za svaki fiksni
$\delta>0$ na kraju vrijedi $t_P(n)\le n^\delta$.
To uklanja fiksnu potenciju u faktoru mjesta pri fiksnom primarnom rezu.
Nema zaključka s $\varepsilon=0$ ili efektivne tvrdnje o malim $n$.
Dodatak ne ulazi u zavisnosti završnog teorema.
