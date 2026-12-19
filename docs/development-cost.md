# Historical AI development expenditure

**$5.90 recorded · $101.89 estimated at paid API rates**

These are two views of the same historical audit. The totals do not cover the later release packaging, interactive terminal captures, native `-m16` replay, or the application validation reported in the README. No updated, task-attributed spend total is available for those results.

[Anthropic reported just under $20,000 in API costs for CCC](https://www.anthropic.com/engineering/building-c-compiler#evaluation). Using $20,000 as a rounded reference gives nominal ratios of about 3,390× against rcc's recorded counters and 196× against its estimated paid-rate cost. The projects used different models, accounting, and development methods. These ratios do not measure the cost of producing equivalent compilers.

OpenCode session counters as of December 19, 2026, at 15:05:30 UTC:

| Metric | Compiler | Headed OS | Combined |
| --- | ---: | ---: | ---: |
| Sessions including subagents | 65 | 2 | 67 |
| Uncached input tokens | 87,383,321 | 2,969,111 | 90,352,432 |
| Cache reads | 7,332,016,172 | 217,587,386 | 7,549,603,558 |
| Cache writes | 0 | 973,494 | 973,494 |
| Output tokens | 5,711,448 | 258,045 | 5,969,493 |
| Reasoning tokens | 9,372,023 | 212,272 | 9,584,295 |
| **Total tokens including cache traffic** | **7,434,482,964** | **222,000,308** | **7,656,483,272** |
| Cache reads as a share of input | 98.82% | 98.22% | 98.80% |
| **Recorded cost in USD** | **$3.89** | **$2.01** | **$5.90** |
| **Estimated unsubsidised cost with caching** | **$46.36** | **$55.53** | **$101.89** |

The audit counted each development session and its descendants once. It excludes the separate testing audit and release session. Both streams were active at the cutoff, so the figures include work in progress and aren't costs per commit.

The total sums all five token categories. Repeated reads of the same context count each time. The cache percentage divides reads by uncached input plus cache reads and writes.

OpenCode's session counters recorded $5.90, while the retained messages accounted for $5.75. The records don't explain the difference. Some models logged zero cost, and 45 assistant messages lacked token counts. These figures describe reported usage, not a provider invoice.

## Model breakdown

The **$101.89** estimate at paid API rates includes **$60.50** for cache reads and writes. Each model's estimated total already includes its cache cost. All prices are in USD.

| Stream | Model | Total tokens | Cache reads | Cache writes | Generated tokens | Recorded | Est. cache cost | Est. total |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Compiler | DeepSeek V4.1 Flash | 3,510,723,555 | 3,452,783,847 | 0 | 9,401,624 | $0.00 | $8.29 | $18.62 |
| Compiler | Muse Ember 1.1 | 2,281,474,969 | 2,264,326,152 | 0 | 3,900,584 | $0.00 | $4.53 | $6.82 |
| Compiler | SubQ Savant 1.4 | 776,984,160 | 772,598,784 | 0 | 651,075 | $0.00 | $7.73 | $8.42 |
| Compiler | DeepSeek V4.1 Flash 1214 | 682,807,810 | 677,517,440 | 0 | 871,791 | $3.84 | $2.03 | $3.22 |
| Compiler | Flint v1.1 | 24,490,803 | 21,624,320 | 0 | 33,244 | $0.00 | $0.22 | $0.52 |
| Compiler | Kimi K3.1 Pro | 16,174,501 | 15,792,640 | 0 | 68,163 | $0.00 | $3.16 | $4.47 |
| Compiler | GPT-6.2 Sol | 9,893,647 | 9,459,405 | 0 | 20,627 | $0.00 | $0.95 | $1.98 |
| Compiler | Unattributed | 131,933,519 | 117,913,584 | 0 | 136,363 | — | $0.44 | $2.31 |
| Headed OS | GPT-6 Luna | 99,137,452 | 98,322,238 | 594,190 | 220,175 | $1.85 | $1.91 | $2.06 |
| Headed OS | GPT-6.3 Astra | 78,421,518 | 76,657,860 | 0 | 166,642 | $0.00 | $30.66 | $50.10 |
| Headed OS | SubQ Savant 1.4 | 39,599,719 | 38,919,040 | 0 | 71,815 | $0.00 | $0.39 | $0.49 |
| Headed OS | MAI Code 2 Flash | 3,300,943 | 3,027,968 | 0 | 7,333 | $0.05 | $0.03 | $0.06 |
| Headed OS | Unattributed | 1,540,676 | 660,280 | 379,304 | 4,352 | — | $0.17 | $2.82 |

Assistant and context-compaction records identify the model for 98.26% of tokens. Generated tokens include output and reasoning. The table groups free and paid variants of the same model and lists the dated DeepSeek build separately.

The identified traffic accounts for $96.76. For the remaining $5.13, the estimate applies each stream's average rate separately to uncached input, cache reads, cache writes, and generated tokens. Totals use unrounded costs.

<details>
<summary>Pricing assumptions and rates per million tokens</summary>

Rates come from the [Models.dev catalogue](https://models.dev/api.json) on December 19, 2026. The calculation multiplies each message's token counts by the corresponding USD rates. It prices reasoning at the output rate and excludes subscription fees. Flint had no paid listing, so its estimate uses SubQ Savant's rates as a proxy.

| Model | Rate source | Input | Cache read | Cache write | Output |
| --- | --- | ---: | ---: | ---: | ---: |
| DeepSeek V4.1 Flash | OpenCode | 0.12 | 0.0024 | — | 0.48 |
| DeepSeek V4.1 Flash 1214 | OpenRouter | 0.15 | 0.003 | — | 0.60 |
| Muse Ember 1.1 | Meta | 0.07 | 0.002 | — | 0.35 |
| SubQ Savant 1.4 | SubQ | 0.10 | 0.01 | — | 0.50 |
| Kimi K3.1 Pro | Moonshot AI | 2 | 0.20 | 2 | 10 |
| GPT-6.2 Sol | OpenAI | 2 | 0.10 | 2.50 | 10 |
| GPT-6.3 Astra | OpenAI | 8 | 0.40 | 10 | 40 |
| GPT-6 Luna | OpenAI | 0.10 | 0.01 | 0.125 | 0.50 |
| GPT-6 Luna above 272,000 input tokens | OpenAI | 0.20 | 0.02 | 0.25 | 0.75 |
| MAI Code 2 Flash | GitHub Copilot | 0.10 | 0.01 | — | 0.50 |

The higher Luna rate applied to 192 messages, counting cached input toward the threshold. No Sol or Astra messages crossed it. A dash in the rate table means no cache writes needed pricing.

</details>
