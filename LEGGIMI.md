# Dalla purezza Wilson alla lacuna spettrale in ogni fase

Andrea Lelio Ciampolillo · 1.0.1 · dicembre 2026

Archiviato su Zenodo: [doi:10.5281/zenodo.25632167](https://doi.org/10.5281/zenodo.25632167) (versione 1.0.1). Il DOI per tutte le versioni è [10.5281/zenodo.25632166](https://doi.org/10.5281/zenodo.25632166). Per citare questo lavoro, vedi [CITATION.cff](CITATION.cff).

[Articolo in inglese](paper/p1.pdf) · [Sorgente LaTeX](paper/p1.tex) · [Mappa dei teoremi](README.md) · [Verifiche](docs/VERIFICATION.md)

## P1 6/6 è un’implicazione condizionale

Per la stessa famiglia Wilson C, la stessa estrazione f e la stessa tabella S, il teorema di base ha tre premesse. F (YM.Spec.Final C f S) e L (YM.EveryPhase.Almanac F) forniscono la costruzione e le sue fasi. McircleAlong (wilsonFamily C) t₀ richiede ψ ≤ 1/4097 uniformemente in tutti i volumi sufficientemente grandi e, per ciascuno, in tutti i cutoff sufficientemente fini, con uno stesso t₀ > 0. Esiste p₀ tale che per ogni p ≥ p₀ esiste k₀(p) tale che per ogni k ≥ k₀(p) si trova un intero 3 ≤ P ≤ Dₖ t₀. Per entrambi gli integrali si tengono fissi il coupling βₖ,ₚ della famiglia e il lato spaziale 2P. Vale ψ = 2 log Z(2P,P) − log Z(2P,2P). In ogni fase, sotto Δ = log(63/32)/t₀ il proiettore è quello del vuoto e la banda aperta (0, Δ) è priva di spettro. La stima uniforme fisica resta aperta. La premessa impone già, in ogni scatola finita di prova, un gap maggiore di 9/t₀ in unità fisiche ([FiniteSeed.witnessBox](lean/FiniteSeedGap.lean)). Il teorema lo trasferisce ai volumi maggiori e a ogni fase.

Il periodo può variare con p e k. Una sola coppia di indici o una diagonale di scatole favorevoli non basta. I sei passaggi si riferiscono alla prova logica. L’origine del criterio numerico è descritta nel [preprint di Bhattacharjee e colleghi](https://github.com/anaxia-research/4Y-M/blob/37e093c90fa2b488ce9c360aa3416a5a80c35dae/Paper-2/source/sec/06e_continuum.tex#L11-L36). Qui il passaggio dagli integrali finiti ai proiettori spettrali è formalizzato sulla [costruzione Wilson importata](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464).

La conclusione qualitativa non è nuova. [da Silva Junior](https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean/tree/523c908) deduce già in Lean un gap e una sola fase dallo stesso difetto rettangolare, con soglia 0,008, sulla revisione di novembre della costruzione. Per il gap, lo stesso repository allenta la soglia a 0,058 per lati di almeno 256, grazie a un teorema di SYLforge. Il nostro 1/18 non è quindi la soglia più permissiva nota. Idee vicine ai test su due sezioni e a tempo logaritmico compaiono in [ururk](https://github.com/ururk/yang-mills-stress-gap/tree/9eff305) e [SYLforge](https://github.com/SYLforge/yang-mills-spectral-tests/tree/6235f22). Questo lavoro è una formalizzazione indipendente con un tasso esplicito migliore per SU(2) e un’equivalenza con un test su un solo toro.

Esiste inoltre una [riduzione formalizzata di Sessford](https://github.com/Agience/entroptics-mass-gap/blob/e1f389cc82e136d1551c79c40ebf44ea33ba706d/research/paper/openai-route.tex) da un’altra disuguaglianza finita sulla stessa costruzione, con ulteriori ipotesi dichiarate. L’articolo confronta ipotesi e conclusioni.

Il nucleo R2 è riprodotto integralmente, con 167 file Lean. I 70 moduli aggiuntivi comprendono l’istanza per il gruppo matriciale SU(2), le stime quantitative, il test su due sezioni temporali opposte e il test a tempi logaritmici. La tabella [origin.tsv](metadata/origin.tsv) separa le due parti.

- In [SU2Endpoint.lean](lean/SU2Endpoint.lean) si costruisce un esempio per F e L con fasi abitate e vuoto normalizzato. Che la teoria non contenga solo il vuoto segue da un altro teorema, `SU2.sees` in [FractionSU2.lean](lean/FractionSU2.lean). [GibbsSU2.lean](lean/GibbsSU2.lean) controlla separatamente una coppia di tori 8³ × 4 e 8³ × 8 a β = 2⁻²⁸. Nessuno dei due esempi dimostra la stima uniforme. Il vecchio test vacuo a lato 5 è escluso.
- Con la stessa premessa si ottiene [log(780000)/((4/3)³ t₀)](lean/FractionSU2.lean). Il fattore 8,44938 riguarda due limiti inferiori dimostrabili. Il valore della massa fisica resta ignoto.
- [MixingSU2.lean](lean/MixingSU2.lean) dà una condizione equivalente all’esistenza di un tempo comune, a soglie e tempi diversi. [WindowSU2.lean](lean/WindowSU2.lean) consente un tempo crescente se il difetto diminuisce. Distingue la conclusione su una data estrazione da quella su una estrazione selezionata.

## Controllo

Nella cartella estratta, con Python 3.10 o successivo, Git, Lean e Lake 4.32.0, eseguire nell’ordine seguente.

```sh
python3 replay.py check
python3 test_replay.py
python3 replay.py prepare
python3 replay.py full
python3 replay.py kernel
python3 replay.py quick
```

Il controllo statico e i test Python non compilano Lean. `prepare` ricostruisce i dieci alberi Git inclusi. Sono superflui i 18 archivi storici. Il compilatore e la cache Mathlib restano esterni. `full --no-cache` richiede una compilazione delle dipendenze disponibili dai sorgenti. `quick` richiede una precedente compilazione `full` nella stessa cartella di lavoro. Per verificare solo i due teoremi del nucleo originario usare `base` e poi `kernel-base`.

Il replay locale ha ricompilato 237 moduli e controllato 771 interrogazioni sugli assiomi. Il kernel ha riesaminato la chiusura locale di 112 teoremi. I 72 moduli ricompilati nel controllo breve hanno riprodotto oggetti e risposte. Sono registrati anche [119 avvisi](evidence/warnings.txt).

## Provenienza

I due audit interni storici condividono il log P1-5, in P1-6 uno ha riusato oggetti compilati dell’altro, e non sono indipendenti. Una verifica separata, chiesta dall’autore e assistita da IA, ha riportato il 19 dicembre 2026 **PASS CON RISERVE** sui 175 moduli storici. Il replay qui allegato è quello locale dell’autore e riguarda un insieme diverso di file. Nessuna revisione scientifica indipendente della versione presente è dichiarata.

L’autore, studente triennale di Fisica all’Università di Torino, ha gestito il lavoro di sistemi di IA generativa (Astra 6.3 e Claude Opus 5.6), indirizzandoli quando possibile. Dimostrazioni, codice Lean e documenti sono stati prodotti con l’IA. OpenAI Codex ha assistito le estensioni, gli strumenti di verifica, il confronto bibliografico e la stesura. L’autore ha controllato il lavoro confrontando le IA tra loro, rilanciando Lean e rileggendo i passaggi. Nessun esperto ha rivisto il manoscritto. Per attribuzioni, ambito della licenza Apache-2.0 e distinzione tra codice e manoscritto, vedere [NOTICE](NOTICE) e [provenienza](docs/PROVENANCE-SOURCE.md).
