#!/usr/bin/env bash
# Build data/index.md: one row per Palomar entry (auto-generated, do not edit by hand).
set -euo pipefail
cd "$(dirname "$0")/.."
{
  echo "# Palomar 索引（自動生成）"
  echo
  echo "取得日時: $(cat data/FETCHED_AT)。MSC 68Q / 68W / 65 / 68R に該当する $(jq length data/palomar_algo.json) 件。"
  echo "\`AI\` 列は概要中に AI 関与の記述（AI / agent / GPT / Claude / Codex など）があるかの機械判定で、目安にすぎない。"
  echo
  echo "| 登録日 | タイトル | MSC | AI | リポジトリ |"
  echo "|---|---|---|---|---|"
  jq -r '.[] |
    [ .published_at[0:10],
      ("[" + (.title|gsub("\\|";"/")) + "](https://palomar-registry.org/entry?id=" + .id + "&version=" + (.version|tostring) + ")"),
      ([.classification.msc2020[] | select(test("^(68|65)"))] | join(", ")),
      (if (.abstract|test("\\bAI\\b|agent|GPT|Claude|Codex|Gemini|language model|Aristotle";"")) then "✓" else "" end),
      ("[" + .source.repository + "](https://github.com/" + .source.repository + ")")
    ] | "| " + join(" | ") + " |"' data/palomar_algo.json
} > data/index.md
echo "wrote data/index.md ($(grep -c '^| 20' data/index.md) rows)"
